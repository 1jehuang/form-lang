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

private theorem initialized (s : St) : Run B.entry s B.arguments (init s) [] := by
  exact stores s 12005 [0,1,0,0,0,0,0] B.arguments (by decide) (by decide) (by simp)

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

private theorem bounded (s : St) (ok : header s.mem = true) : header (init s).mem = true := by
  simp only [header,init_same s 12000 (by decide),init_same s 12001 (by decide),
    init_same s 12002 (by decide),init_same s 12003 (by decide),init_same s 12013 (by decide),
    init_same s 12014 (by decide)]
  exact ok

private theorem ready (s : St) :
    Regs s.mem 0 (mode (args (init s))) ∧
      (mode (args (init s))).regs R.job = s.mem 12000 ∧ (mode (args (init s))).mem = (init s).mem := by
  have sel : (args (init s)).mem 12012 = s.mem 12012 := init_same s 12012 (by decide)
  dsimp only [mode]
  split
  · rename_i big
    have high : s.mem 12012 = 524288 := sel.symm.trans big
    refine ⟨⟨rfl,rfl,init_same s 12001 (by decide),init_same s 12002 (by decide),init_same s 12003 (by decide),?_⟩,
      init_same s 12000 (by decide),rfl⟩
    rw [high]; rfl
  · rename_i small
    have low : s.mem 12012 ≠ 524288 := fun e => small (sel.trans e)
    refine ⟨⟨rfl,rfl,init_same s 12001 (by decide),init_same s 12002 (by decide),init_same s 12003 (by decide),?_⟩,
      init_same s 12000 (by decide),rfl⟩
    simp only [budget,large,beq_iff_eq,ite_eq_right low]
    rfl

private theorem fill_inv (s t : St) (same : t.mem = (init s).mem) :
    Keep s.mem (fill t).mem ∧ Clear (fill t).mem := by
  have data : (fill t).mem = write (init s).mem 12100 fragments := by
    change write t.mem 12100 fragments = _
    rw [same]
  rw [data]
  have clear : Clear (init s).mem := ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨⟨fun i hi => ?_,write_at⟩,clear.transport (fun i hi => write_out (.inl (by omega)))⟩
  have off := hi.2.2.1
  rw [write_out]
  · exact init_same s i hi.2.1
  · change i < 12100 ∨ 12100 + 12 ≤ i
    omega

/-- No premise about old statuses or a successful parser is needed. -/
theorem start (s : St) (ok : header s.mem = true) :
    ∃ t, Run B.entry s B.next_job t [] ∧ Next s.mem (s.mem 12000) 0 t := by
  obtain ⟨regs,job,same⟩ := ready s
  obtain ⟨keep,clear⟩ := fill_inv _ _ same
  exact ⟨_,(initialized s).trans ((arguments _).trans
    ((bounds _ (bounded s ok)).trans ((configure _).trans (filled _)))),keep,clear,
    regs.transport (fun _ _ => rfl),job⟩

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
      At t.mem 12005 [1,0,0,0,0,0,0] := by
  refine ⟨_,path pre,?_,pre.regs.checked,?_⟩
  · intro i hi
    have off := hi.2.1
    simp only [publish,store,HostPort.store,Isa.upd,ite_eq_right (show i ≠ 12005 by omega),
      ite_eq_right (show i ≠ 12006 by omega),ite_eq_right (show i ≠ 12007 by omega)]
    exact pre.keep.same i hi
  · simp only [At_cons,At_nil,and_true]
    exact ⟨rfl,rfl,rfl,pre.clear.code,pre.clear.index,pre.clear.start,pre.clear.size⟩

end Finish
end FormLang.Stage2.HostedProof
