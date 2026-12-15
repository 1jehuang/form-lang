import FormLang.Architecture.ServiceResidentPacked
import FormLang.Architecture.ServiceResidentAdmission
import FormLang.Sys.KResidentProof

/-! The submission array is indexed by owner. Pending rows can be read in
any order, but all owners not listed have a fully zeroed record. Peer
preservation is byte-precise even across shared boundary words. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Intake
open Backend.X64 Sys.KServiceSession Sys.KResident
open Scrub.Low (byte)
open ServiceResidentPacked (place placed clear cleared)

def Empty (x : XSt) (i : Nat) :=
  ∀ d, d < 271 → byte x (Admission.start i + d) = 0

structure Pending (x : XSt) (fs : List Frame) : Prop where
  rows : ∀ f ∈ fs, Admission.Row x f
  nodup : (fs.map Frame.owner).Nodup
  empty : ∀ i, i < 16 → i ∉ fs.map Frame.owner → Empty x i

variable {x y : XSt} {i : Nat} {f : Frame} {fs gs : List Frame}

private theorem read_iff {a : Nat} {bs : Bytes} :
    Admission.read x a bs.length = bs ↔ ∀ d (hd : d < bs.length), byte x (a+d) = bs[d].toNat := by
  constructor
  · intro eq d hd
    have atByte := Admission.read_byte x a bs.length d hd
    rw [eq, getElem?_pos bs d hd] at atByte
    rw [Option.some.inj atByte, Admission.octet_nat]
  · intro bytes
    apply List.ext_getElem (Admission.read_length _ _ _)
    intro d hd hb
    have atByte := Admission.read_byte x a bs.length d hb
    rw [getElem?_pos (Admission.read x a bs.length) d hd] at atByte
    rw [Option.some.inj atByte]
    exact UInt8.toNat_inj.mp ((Admission.octet_nat _ _).trans (bytes d hb))

private theorem row_keep (row : Admission.Row x f)
    (same : ∀ d, d < 271 → byte y (Admission.start f.owner + d) =
      byte x (Admission.start f.owner + d)) : Admission.Row y f := by
  refine ⟨row.owner, row.size, (same 0 (by decide)).trans row.tag, ?_, read_iff.mpr ?_⟩
  · rw [same 1 (by decide), same 2 (by decide), row.count]
  · intro d hd
    have size := row.size
    rw [Nat.add_assoc, same (3+d) (by omega), ← Nat.add_assoc]
    exact read_iff.mp row.payload d hd

private theorem Empty.keep (e : Empty x i)
    (same : ∀ d, d < 271 → byte y (Admission.start i + d) = byte x (Admission.start i + d)) :
    Empty y i := fun d hd => (same d hd).trans (e d hd)

theorem Pending.transport (p : Pending x fs)
    (frame : ∀ a, 0x11c100 ≤ a → a < 0x11d1f0 → y.m.mem a = x.m.mem a) : Pending y fs := by
  have same (j : Nat) (hj : j < 16) (d : Nat) (hd : d < 271) :
      byte y (Admission.start j + d) = byte x (Admission.start j + d) := by
    rw [byte, byte, frame _ (by unfold cell Admission.start; omega)
      (by unfold cell Admission.start; omega)]
  exact ⟨fun g hg => row_keep (p.rows g hg) (same _ (p.rows g hg).owner), p.nodup,
    fun j hj absent => (p.empty j hj absent).keep (same j hj)⟩

/-- Only the selected row is consumed. In particular, the last clear
restores the all-empty precondition for the next batch. -/
theorem Pending.pop (p : Pending x (f :: fs)) : Pending (clear x f.owner) fs := by
  have done := cleared x f.owner (p.rows f (.head _)).owner
  obtain ⟨absent, unique⟩ := List.nodup_cons.mp p.nodup
  refine ⟨?_, unique, ?_⟩
  · intro g hg
    have row := p.rows g (.tail _ hg)
    exact row_keep row (done.keep.other _ row.owner
      (fun eq => absent (List.mem_map.mpr ⟨g,hg,eq⟩)))
  · intro j hj free
    by_cases eq : j = f.owner
    · subst j; exact done.zero
    · exact (p.empty j hj (by simp [eq, free])).keep (done.keep.other j hj eq)

/-- Physical arrival order, before the cyclic service permutation. -/
def ingest (x : XSt) (fs : List Frame) :=
  fs.foldl (fun y g => place y g.owner g.packet) x

def receive (x : XSt) (b : Batch) := ingest x b.submitted

private theorem snocInd {P : List Frame → Prop} (nil : P [])
    (append_singleton : ∀ fs f, P fs → P (fs ++ [f])) (fs : List Frame) : P fs := by
  suffices all : ∀ gs : List Frame, P gs.reverse by simpa using all fs.reverse
  intro gs
  induction gs with
  | nil => exact nil
  | cons f gs ih => rw [List.reverse_cons]; exact append_singleton _ f ih

private theorem installed (p : Pending x []) (unique : (fs.map Frame.owner).Nodup)
    (fits : ∀ g ∈ fs, g.owner < 16 ∧ g.packet.length ≤ 268) :
    Pending (ingest x fs) fs ∧ (∀ q, (ingest x fs).r q = x.r q) ∧
    ∀ a, (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → (ingest x fs).m.mem a = x.m.mem a := by
  induction fs using snocInd with
  | nil => exact ⟨p, fun _ => rfl, fun _ _ => rfl⟩
  | append_singleton fs f ih =>
    have split := unique
    rw [List.map_append] at split
    have parts := List.nodup_append.mp split
    obtain ⟨old, regs, away⟩ := ih parts.1 (fun g hg => fits g (List.mem_append_left _ hg))
    obtain ⟨hi, hs⟩ := fits f (by simp)
    have done := placed (ingest x fs) f.owner f.packet hi hs
    have step : ingest x (fs ++ [f]) = place (ingest x fs) f.owner f.packet := by
      simp [ingest]
    rw [step]
    refine ⟨⟨?_, unique, ?_⟩, fun q => (done.keep.regs q).trans (regs q),
      fun a ha => (done.keep.frame a ha).trans (away a ha)⟩
    · intro g hg
      rcases List.mem_append.mp hg with prev | last
      · have row := old.rows g prev
        exact row_keep row (done.keep.other _ row.owner (fun eq =>
          parts.2.2 _ (List.mem_map_of_mem prev) _ (.head _) eq))
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨hi, hs, done.tag, done.count, read_iff.mpr done.payload⟩
    · intro j hj free
      simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
        not_or] at free
      exact (old.empty j hj free.1).keep (done.keep.other j hj free.2)

private theorem physical {h s b} (ok : Batch.Valid h s b) :
    (b.submitted.map Frame.owner).Nodup ∧
    ∀ g ∈ b.submitted, g.owner < 16 ∧ g.packet.length ≤ 268 := by
  constructor
  · rw [Batch.submitted, List.map_map]
    change (b.packets.map Prod.fst).Nodup
    rw [ok.ids]
    exact List.filter_sublist.nodup List.nodup_range
  · intro g hg
    obtain ⟨pair, mem, rfl⟩ := List.mem_map.mp hg
    have id : pair.1 ∈ owners b.mask := ok.ids ▸ List.mem_map_of_mem mem
    exact ⟨List.mem_range.mp (List.mem_filter.mp id).1, ok.sizes pair mem⟩

/-- At each physical boundary every remaining destination is still all zero. -/
theorem fresh {h s b} (ok : Batch.Valid h s b) (p : Pending x [])
    (split : b.submitted = fs ++ gs) :
    Pending (ingest x fs) fs ∧ ∀ g ∈ gs, Empty (ingest x fs) g.owner := by
  obtain ⟨unique, fits⟩ := physical ok
  rw [split, List.map_append] at unique
  rw [split] at fits
  obtain ⟨left, _, apart⟩ := List.nodup_append.mp unique
  have rows := (installed p left (fun g hg => fits g (List.mem_append_left _ hg))).1
  refine ⟨rows, fun g hg => rows.empty _ (fits g (List.mem_append_right _ hg)).1 ?_⟩
  exact fun mem => apart _ mem _ (List.mem_map_of_mem hg) rfl

/-- Abstract input placement, not execution of a controller. -/
theorem load {h s b x} (ok : Batch.Valid h s b) (_cursor : s.cursor < 16) (p : Pending x []) :
    Pending (receive x b) ((play s b).entries.map Entry.frame) ∧
    (∀ q, (receive x b).r q = x.r q) ∧
    ∀ a, (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → (receive x b).m.mem a = x.m.mem a := by
  obtain ⟨unique, fits⟩ := physical ok
  obtain ⟨rows, frame⟩ := installed p unique fits
  have ids := ok.permutation.map Frame.owner
  exact ⟨⟨fun g hg => rows.rows g (ok.permutation.mem_iff.mp hg),
    ids.nodup_iff.mpr unique, fun j hj free => rows.empty j hj (free ∘ ids.mem_iff.mpr)⟩, frame⟩

#print axioms Pending.transport
#print axioms Pending.pop
#print axioms fresh
#print axioms load
end FormLang.Architecture.ServiceResidentWitnessElf.Intake
