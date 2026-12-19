import FormLang.Stage2.HostedProofFrame

/-! Execute the prologue and the normal end of the checked stream. Both
profiles are covered. The incoming registers, status and output fragments
are arbitrary. Only the actual header bounds are used to reach `next_job`. -/
namespace FormLang.Stage2.HostedProof
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

private theorem literalStore {p q : Code} {s t : St} {a v : Fin (2^64)}
    (off : a.val ≠ 9999) (small : a.val < 33554432) (tail : Run p (store s a.val v.val) q t []) :
    Run (.scalar (.store (.lit a) (.lit v)) :: p) s q t [] :=
  Run.store off trivial trivial small tail

private theorem literalRead {p q : Code} {s t : St} {a : Fin (2^64)} {r : Fin 22}
    (small : a.val < 33554432) (tail : Run p (setReg s r (s.mem a.val)) q t []) :
    Run (.scalar (.assign r (.load (.lit a))) :: p) s q t [] :=
  Run.assign ⟨trivial,small⟩ tail

namespace Entry

private def word (n : Nat) : Fin (2^64) := ⟨n % 2^64,Nat.mod_lt _ (by decide)⟩

private def literals (k : Nat) : Cells → Code → Code
  | [], q => q
  | x :: xs, q => .scalar (.store (.lit (word k)) (.lit (word x))) :: literals (k+1) xs q

private theorem stores (s : St) (k : Nat) (xs : Cells) (q : Code)
    (lo : 9999 < k) (hi : k + xs.length ≤ 33554432) (bytes : ∀ x ∈ xs, x < 2^64) :
    Run (literals k xs q) s q (serve s (write s.mem k xs)) [] := by
  induction xs generalizing k s with
  | nil => exact Run.refl
  | cons x xs ih =>
    rw [List.length_cons] at hi
    have addr : (word k).val = k := Nat.mod_eq_of_lt (by omega)
    have data : (word x).val = x := Nat.mod_eq_of_lt (bytes _ (.head _))
    rw [literals]
    refine literalStore (by omega) (by omega) ?_
    rw [addr,data,write]
    exact ih (store s k x) (k+1) (by omega) (by omega) (List.forall_mem_cons.mp bytes).2

def init (s : St) := serve s (write s.mem 12005 [0,1,0,0,0,0,0])

def args (s : St) :=
  let t := setReg s R.job (s.mem 12000)
  let t := setReg t R.end (s.mem 12001)
  let t := setReg t R.image (s.mem 12002)
  setReg t R.size (s.mem 12003)

def mode (s : St) :=
  let t := setReg s R.base 17301504
  let t := setReg t R.checked 0
  let t := setReg t R.budget 131072
  if s.mem 12012 = 524288 then setReg t R.budget 786432 else t

def fill (s : St) := serve s (write s.mem 12100 fragments)

private theorem initialized (s : St) : Run B.entry s B.clear (init s) [] := by
  exact stores s 12005 [0,1,0,0,0,0,0] B.clear (by decide) (by decide) (by simp)

private theorem arguments (s : St) : Run B.arguments s B.bounds (args s) [] := by
  iterate 4 refine literalRead (by decide) ?_
  exact Run.refl

private theorem bounds (s : St) (ok : header s.mem = true) :
    Run B.bounds (args s) B.configure (args s) [] := by
  obtain ⟨job,last,span,image,size,both,source,payload⟩ := of_decide_eq_true ok
  have room : s.mem 12002 + s.mem 12003 < 2^64 := by omega
  refine Run.no (decide_eq_false (Nat.not_lt.mpr job)) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr last)) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr span)) ⟨trivial,trivial⟩ trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr image)) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr size)) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr both)) ⟨trivial,trivial,room⟩ trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr source)) ⟨trivial,show 12013 < 33554432 by decide⟩ trivial ?_
  exact Run.no (decide_eq_false (Nat.not_lt.mpr payload)) ⟨trivial,show 12014 < 33554432 by decide⟩ trivial Run.refl

private theorem base {s t : St} {p q : Code} (cont : Run p (setReg s R.base 17301504) q t []) :
    Run (.scalar (.assign R.base (.bin (.lit 16777216) .add (.lit 524288))) :: p) s q t [] := by
  refine Run.assign ⟨trivial,trivial,show 16777216 + 524288 < 2^64 by decide⟩ ?_
  have eq : (NamedScalar.Expr.bin (n := 22) (.lit 16777216) .add (.lit 524288)).eval s = 17301504 := by
    change (16777216 : Nat) + 524288 = 17301504
    decide
  rw [eq]
  exact cont

private theorem configure (s : St) : Run B.configure s B.fragments (mode s) [] := by
  refine base (Run.assign trivial (Run.assign trivial ?_))
  dsimp only [mode]
  split
  · rename_i big
    exact Run.no (decide_eq_false fun ne => ne big) ⟨trivial,show 12012 < 33554432 by decide⟩ trivial
      (Run.assign trivial (Run.label Run.refl))
  · rename_i small
    exact Run.yes (l := .fragments) (decide_eq_true small) ⟨trivial,show 12012 < 33554432 by decide⟩ trivial Run.refl

private theorem filled (s : St) : Run B.fragments s B.next_job (fill s) [] := by
  have path := stores s 12100 fragments (.label Label.next_job.bytes :: B.next_job)
    (by decide) (by decide) (by simp [fragments])
  exact path.thenSilent (Run.label Run.refl)

private theorem init_same (s : St) (i : Nat) (off : i < 12005 ∨ 12011 < i) :
    (init s).mem i = s.mem i := write_out off

private structure Reset (s u : St) (k : Nat) : Prop where
  frame : Preserved s.mem u.mem
  status : Clear u.mem
  image : u.mem 12016 = 0
  cells : ∀ i, 12020 ≤ i → i < k → u.mem i = 0

private theorem loop (s u : St) (n k : Nat) (lo : 12020 ≤ k) (last : k+n = 12046)
    (ptr : u.regs R.p = k) (inv : Reset s u k) :
    ∃ t, Run B.clear_results u B.arguments t [] ∧ Reset s t 12047 := by
  induction n generalizing u k with
  | _ =>
    let v := setReg (store u k 0) R.p (k+1)
    have step : Reset s v (k+1) := by
      have same (i : Nat) (ne : i ≠ k) : v.mem i = u.mem i := ite_eq_right ne
      refine ⟨fun i hi => (same i ?_).trans (inv.frame i hi),
        inv.status.transport (fun i hi => same i (by omega)),
        (same _ (by omega)).trans inv.image, fun i l h => ?_⟩
      · unfold Protected at hi; omega
      · by_cases eq : i = k
        · subst i; exact ite_eq_left rfl
        · exact (same i eq).trans (inv.cells i l (by omega))
    have vp : v.regs R.p = k+1 := rfl
    suffices tail : ∃ t, Run (.branch ⟨.reg R.p,.le,.lit 12046⟩ Label.clear_results.bytes ::
        B.arguments) v B.arguments t [] ∧ Reset s t 12047 by
      obtain ⟨t,path,post⟩ := tail
      refine ⟨t,Run.store (show u.regs R.p ≠ 9999 by omega) trivial trivial
        (show u.regs R.p < 33554432 by omega) ?_,post⟩
      change Run _ (store u (u.regs R.p) 0) _ _ _
      rw [ptr]
      refine Run.assign ⟨trivial,trivial,show u.regs R.p + 1 < 2^64 by omega⟩ ?_
      change Run _ (setReg (store u k 0) R.p (u.regs R.p + 1)) _ _ _
      rw [ptr]; exact path
    first
    | rename_i n ih
      obtain ⟨t,path,post⟩ := ih v (k+1) (by omega) (by omega) vp step
      exact ⟨t,Run.yes (l := .clear_results) (decide_eq_true (show v.regs R.p ≤ 12046 by omega))
        trivial trivial path,post⟩
    | rw [show k+1 = 12047 by omega] at step
      exact ⟨v,Run.no (decide_eq_false (show ¬ v.regs R.p ≤ 12046 by omega)) trivial trivial Run.refl,step⟩

private theorem reset (s : St) : ∃ u, Run B.entry s B.arguments u [] ∧ Reset s u 12047 := by
  let u := setReg (store (init s) 12016 0) R.p 12020
  have inv : Reset s u 12020 := by
    have same (i : Nat) (ne : i ≠ 12016) : u.mem i = (init s).mem i := ite_eq_right ne
    have status : Clear (init s).mem := ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨fun i hi => (same i (by unfold Protected at hi; omega)).trans (init_same s i hi.2.1),
      status.transport (fun i hi => same i (by omega)),rfl,fun i l h => by omega⟩
  obtain ⟨t,path,post⟩ := loop s u 26 12020 (by decide) (by decide) rfl inv
  exact ⟨t,(initialized s).trans (literalStore (by decide) (by decide)
    (Run.assign trivial (Run.label path))),post⟩

private theorem bounded (s u : St) (frame : Preserved s.mem u.mem) (ok : header s.mem = true) :
    header u.mem = true := by
  simp only [header,frame 12000 (by unfold Protected; decide),frame 12001 (by unfold Protected; decide),
    frame 12002 (by unfold Protected; decide),frame 12003 (by unfold Protected; decide),
    frame 12013 (by unfold Protected; decide),frame 12014 (by unfold Protected; decide)]
  exact ok

private theorem ready (s u : St) (frame : Preserved s.mem u.mem) :
    Regs s.mem 0 (mode (args u)) ∧
      (mode (args u)).regs R.job = s.mem 12000 ∧ (mode (args u)).mem = u.mem := by
  have sel : (args u).mem 12012 = s.mem 12012 := frame 12012 (by unfold Protected; decide)
  dsimp only [mode]
  split
  · rename_i big
    have high : s.mem 12012 = 524288 := sel.symm.trans big
    refine ⟨⟨rfl,rfl,frame 12001 (by unfold Protected; decide),frame 12002 (by unfold Protected; decide),
      frame 12003 (by unfold Protected; decide),?_⟩,frame 12000 (by unfold Protected; decide),rfl⟩
    rw [high]; rfl
  · rename_i small
    have low : s.mem 12012 ≠ 524288 := fun e => small (sel.trans e)
    refine ⟨⟨rfl,rfl,frame 12001 (by unfold Protected; decide),frame 12002 (by unfold Protected; decide),
      frame 12003 (by unfold Protected; decide),?_⟩,frame 12000 (by unfold Protected; decide),rfl⟩
    simp only [budget,large,beq_iff_eq,ite_eq_right low]
    rfl

/-- Clear both kinds of evidence before reading a job, even from an arbitrary
incoming arena. The header and candidate ISA survive initialization. -/
theorem start_clear (s : St) (ok : header s.mem = true) :
    ∃ t, Run B.entry s B.next_job t [] ∧ Next s.mem (s.mem 12000) 0 t ∧
      t.mem 12016 = 0 ∧ ∀ i, 12020 ≤ i → i ≤ 12046 → t.mem i = 0 := by
  obtain ⟨u,path,inv⟩ := reset s
  obtain ⟨regs,job,same⟩ := ready s u inv.frame
  let v := mode (args u)
  have data : (fill v).mem = write u.mem 12100 fragments := by
    change write (mode (args u)).mem 12100 fragments = _
    rw [same]
  have low (i : Nat) (h : i < 12100) : (fill v).mem i = u.mem i := by
    rw [data]; exact write_out (.inl h)
  have keep : Keep s.mem (fill v).mem := by
    rw [data]
    refine ⟨fun i hi => ?_,write_at⟩
    have off := hi.2.2.1
    rw [write_out]
    · exact inv.frame i hi
    · change i < 12100 ∨ 12100 + 12 ≤ i
      omega
  exact ⟨fill v,path.trans ((arguments _).trans
    ((bounds _ (bounded s u inv.frame ok)).trans ((configure _).trans (filled _)))),
    ⟨keep,inv.status.transport (fun i hi => low i (by omega)),
      regs.transport (fun _ _ => rfl),job⟩,(low _ (by decide)).trans inv.image,
    fun i l h => (low i (by omega)).trans (inv.cells i l (by omega))⟩

/-- No premise about old statuses or a successful parser is needed. -/
theorem start (s : St) (ok : header s.mem = true) :
    ∃ t, Run B.entry s B.next_job t [] ∧ Next s.mem (s.mem 12000) 0 t := by
  obtain ⟨t,path,next,_⟩ := start_clear s ok
  exact ⟨t,path,next⟩

end Entry

namespace Finish

def publish (s : St) := store (store (store (store s 12006 1) 12007 0) 12006 0) 12005 1

variable {h : RAM} {s : St}

private theorem path (pre : Next h (h 12001) (h 12004) s) :
    Run B.next_job s B.halt (publish s) [] := by
  have done : s.regs R.job = s.regs R.end := pre.job.trans pre.regs.end.symm
  have eq : s.regs R.checked = s.mem 12004 :=
    pre.regs.checked.trans (pre.keep.header _ (by decide)).symm
  refine literalStore (by decide) (by decide) ?_
  refine Run.yes (l := .finish) (decide_eq_true done) trivial trivial ?_
  refine Run.no (decide_eq_false fun ne => ne eq) trivial ⟨trivial,show 12004 < 33554432 by decide⟩ ?_
  iterate 3 refine literalStore (by decide) (by decide) ?_
  exact Run.label Run.refl

theorem stop (pre : Next h (h 12001) (h 12004) s) :
    ∃ t, Run B.next_job s B.halt t [] ∧ Preserved h t.mem ∧ t.regs R.checked = h 12004 ∧
      At t.mem 12005 [1,0,0,0,0,0,0] ∧ SameResults s.mem t.mem := by
  refine ⟨_,path pre,?_,pre.regs.checked,?_,?_⟩
  · intro i hi
    have off := hi.2.1
    simp only [publish,store,HostPort.store,Isa.upd,ite_eq_right (show i ≠ 12005 by omega),
      ite_eq_right (show i ≠ 12006 by omega),ite_eq_right (show i ≠ 12007 by omega)]
    exact pre.keep.same i hi
  · simp only [At_cons,At_nil,and_true]
    exact ⟨rfl,rfl,rfl,pre.clear.code,pre.clear.index,pre.clear.start,pre.clear.size⟩
  · intro i hi
    unfold ResultCell at hi
    simp only [publish,store,HostPort.store,Isa.upd,ite_eq_right (show i ≠ 12005 by omega),
      ite_eq_right (show i ≠ 12006 by omega),ite_eq_right (show i ≠ 12007 by omega)]

end Finish
end FormLang.Stage2.HostedProof
