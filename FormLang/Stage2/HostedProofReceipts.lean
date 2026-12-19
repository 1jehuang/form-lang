import FormLang.Stage2.HostedProofGuardsHeaders
import FormLang.Stage2.HostedProofRecord

/-! Implementation evidence is an output of the checked job stream, not
an input to the frame tests. A term job relays the parser's image word. An
affine job classifies its actual output against the caller's original ISA.
The cells are provisional: only a successful final verdict licenses use.
This does not assume the parser reports a true theorem. -/
namespace FormLang.Stage2.HostedProof.Guards
open SelfHost ProofDriver ProofJobs

/-- One candidate row consists of four ISA words; the second is the
written register. Only literal/add frames are accepted by the affine checker. -/
def classification (h : RAM) (r : Nat) : Nat :=
  if ∃ k < h 12003 / 4, h (h 12002 + 1 + 4*k) = r then 2 else 1

theorem classified (h : RAM) (r : Nat) :
    classification h r = 2 ↔ Written h (h 12002) (h 12003 / 4) r := by
  unfold classification Written
  split <;> simp_all

/-- Read only the corresponding fields of the parser response. In particular
neither the checker reply nor pre-existing RAM supplies the destination. -/
def mark (h : RAM) (io : Ports) (m : RAM) (j : Job) : RAM :=
  if j.kind = 3 then Isa.upd m 12016 (parsed h io j 524283)
  else if j.kind = 5 then
    let r := parsed h io j (src j + 2)
    Isa.upd m (12020 + r) (classification h r)
  else m

variable {h m u : RAM} {io : Ports} {j : Job} {a n : Nat} {s t : St}

theorem mark_frame (h : RAM) (io : Ports) (j : Job) (same : SameResults m u) :
    SameResults (mark h io m j) (mark h io u j) := by
  intro i hi
  unfold mark
  split
  · simp only [Isa.upd,same i hi]
  split
  · simp only [Isa.upd,same i hi]
  · exact same i hi

/-- Success continuations immediately after the last read-only guard. -/
def receipt (kind : Nat) : Code :=
  if kind = 3 then B.end_actions.tail else if kind = 5 then B.record_affine else B.stage

private theorem retained (pre : Stage h io j a n s) {k : Nat} (cell : ResultCell k)
    (same : ∀ i, i ≠ k → t.mem i = s.mem i)
    (regs : ∀ i, i ≠ R.index → i ≠ R.p → t.regs i = s.regs i) : Stage h io j a n t := by
  unfold ResultCell at cell
  have reg (i : Fin 22) (ok : i ∈ [R.checked,R.base,R.end,R.image,R.size,R.budget]) :
      t.regs i = s.regs i := by
    apply regs <;> rintro rfl <;> revert ok <;> decide
  have live := pre.live
  refine ⟨⟨⟨live.keep.transport ?_, live.clear.transport ?_,live.regs.transport reg,
    (regs _ (by decide) (by decide)).trans live.kind,
    (regs _ (by decide) (by decide)).trans live.count,
    (regs _ (by decide) (by decide)).trans live.names,(same _ (by omega)).trans live.tag⟩,
    (regs _ (by decide) (by decide)).trans pre.job,(regs _ (by decide) (by decide)).trans pre.text,
    (regs _ (by decide) (by decide)).trans pre.stop⟩,?_,
    (regs _ (by decide) (by decide)).trans pre.parser,(regs _ (by decide) (by decide)).trans pre.src,
    (regs _ (by decide) (by decide)).trans pre.words,(same _ (by omega)).trans pre.error⟩
  · intro i hi; unfold Protected at hi; exact same i (by omega)
  · intro i hi; exact same i (by omega)
  · intro i hi; exact (same _ (by omega)).trans (pre.result i hi)

private theorem affine_record (ctx : Context h j a n) (pre : Stage h io j a n s)
    (kind : j.kind = 5) (ok : Pass h io j) :
    ∃ t, Run B.record_affine s B.stage t [] ∧ Stage h io j a n t ∧ t.mem = mark h io s.mem j := by
  obtain ⟨lo,_,pos,_,len,_,_,_,out,_⟩ := (affine_iff kind).mp ok
  simp only [snapshot,read_length] at len
  have size := pre.live.regs.size
  have bound := ctx.layout.image_bound
  have align : s.regs R.size = 4 * (h 12003 / 4) := by omega
  have image := pre.live.regs.image.trans ctx.layout.image
  have ptr : s.regs R.src = 18874368 := by rw [pre.src,src,ite_eq_left kind]
  let r := parsed h io j (src j + 2)
  have read : s.mem (s.regs R.src + 2) = r := by
    rw [pre.src,Nat.add_assoc]
    exact pre.result _ (by rw [src,ite_eq_left kind]; decide)
  have small : r ≤ 26 := by
    unfold r
    rw [cell (i := 2) (frame_at (h := h) (io := io) (j := j)) (by omega)]
    exact out
  obtain ⟨t,path,regs,same,hit,miss⟩ := record_affine (s := s) align (by omega)
    (by omega) (by omega) (by omega) (by omega) (read ▸ small)
  rw [read] at same hit miss
  have liveRead (k : Nat) (hk : k < h 12003 / 4) :
      s.mem (h 12002 + 1 + 4*k) = h (h 12002 + 1 + 4*k) := by
    have := ctx.layout.image
    exact pre.live.keep.same _ (by unfold Protected; omega)
  have observed : Written s.mem (s.regs R.image) (h 12003 / 4) r ↔
      Written h (h 12002) (h 12003 / 4) r := by
    rw [pre.live.regs.image]
    constructor <;> rintro ⟨k,hk,eq⟩ <;> refine ⟨k,hk,?_⟩
    · rw [← liveRead k hk]; exact eq
    · rw [liveRead k hk]; exact eq
  refine ⟨t,path,retained pre (k := 12020+r) (Or.inr (by omega)) same regs,?_⟩
  rw [mark,ite_eq_right (show j.kind ≠ 3 by omega),ite_eq_left kind]
  change t.mem = Isa.upd s.mem (12020 + r) (classification h r)
  funext i
  by_cases eq : i = 12020 + r
  · subst i
    rw [Isa.upd,ite_eq_left rfl,classification]
    split
    · rename_i yes; exact hit.mpr (observed.mpr yes)
    · rename_i no; exact miss.mpr (fun yes => no (observed.mp yes))
  · rw [Isa.upd,ite_eq_right eq]; exact same _ eq

theorem record (ctx : Context h j a n) (pre : Stage h io j a n s) (ok : Pass h io j) :
    ∃ t, Run (receipt j.kind) s B.stage t [] ∧ Stage h io j a n t ∧ t.mem = mark h io s.mem j := by
  by_cases term : j.kind = 3
  · let t := store s 12016 (s.mem (s.regs R.base - 5))
    have addr : s.regs R.base - 5 < 33554432 := by rw [pre.live.regs.base]; decide
    rw [receipt,ite_eq_left term]
    refine ⟨t,Run.store (show 12016 ≠ 9999 by decide) trivial ⟨⟨trivial,trivial⟩,addr⟩
      (show 12016 < 33554432 by decide) (Run.jump (l := .stage) Run.refl),
      retained pre (k := 12016) (Or.inl rfl) (fun _ ne => ite_eq_right ne) (fun _ _ _ => rfl),?_⟩
    have value : s.mem (s.regs R.base - 5) = parsed h io j 524283 := by
      rw [pre.live.regs.base]; exact pre.result 524283 (by decide)
    rw [mark,ite_eq_left term,← value]; rfl
  rw [receipt,ite_eq_right term]
  by_cases aff : j.kind = 5
  · rw [ite_eq_left aff]; exact affine_record ctx pre aff ok
  rw [ite_eq_right aff,mark,ite_eq_right term,ite_eq_right aff]
  exact ⟨s,Run.refl,pre,rfl⟩

end FormLang.Stage2.HostedProof.Guards
