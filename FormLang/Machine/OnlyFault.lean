import FormLang.Machine.Proc
import FormLang.Machine.Refine
import FormLang.Machine.Observable

namespace FormLang.Machine.OnlyFault
open Proc Observable

def DE (s : Stmt) (f : Frame) : Prop :=
  match s with
  | .binary _ .div _ y | .binary _ .rem _ y => Val.get f y = 0
  | _ => False

theorem eval_none_iff (s : Stmt) (q : Nat) (f : Frame) (r : Regs) :
    s.eval q f r = none ↔ DE s f := by
  cases s with
  | binary i op x y =>
    cases op <;> simp [Stmt.eval, Op.apply, DE] <;> split <;> simp_all
  | _ => simp [Stmt.eval, DE]

theorem accepted_iff {code : Code} {p q : Nat} {s : Stmt} (t : CPU)
    (h : verify code p s = some q) :
    run code (lower s).cost p t = none ↔ DE s t.f :=
  (fault_iff h).trans (eval_none_iff ..)

private theorem earlier {c : Code} {n p : Nat} {t : CPU} {v : Nat × CPU}
    (h : run c n p t = some v) : ∀ k ≤ n, run c k p t ≠ none := by
  intro k le bad
  rw [← Nat.add_sub_of_le le, run_add, bad] at h
  contradiction

/-- Every machine tick through the prefix succeeds. The next site traps. -/
theorem generated_fault {code : Code} {ss path : List Site}
    {u : Nat × CPU} {x : Out}
    (all : ∀ s ∈ ss, verify code s.pc s.stmt = some s.fall)
    (a : Agrees u x) (h : Ready ss x path)
    (bad : run code (cost path) u.1 u.2 = none) :
    ∃ pre s tail y v, path = pre ++ s :: tail ∧ Runs ss x pre y ∧
      run code (cost pre) u.1 u.2 = some v ∧ Agrees v y ∧
      (∀ k ≤ cost pre, run code k u.1 u.2 ≠ none) ∧
      s ∈ ss ∧ y.pc = s.pc ∧ Visible s y ∧ DE s.stmt y.frame ∧
      run code s.cost v.1 v.2 = none := by
  obtain ⟨pre,s,tail,y,v,eq,steps,done,b,m,p,vis,e⟩ := Verified.reflect_failure all a h bad
  exact ⟨pre,s,tail,y,v,eq,steps,done,b,earlier done,m,p,vis,
    (eval_none_iff s.stmt s.fall y.frame (Observable.regs y)).mp e,
    (Verified.fault all m b (b.1.trans p) vis).mpr e⟩

/-- Specialization to a contiguous translated kernel suffix. -/
theorem first_fault {file : File} {base : Nat} {ss path : List Site}
    {u : Nat × CPU} {x : Out} (ok : chain (text file) base ss = true)
    (a : Agrees u x) (h : Ready ss x path)
    (bad : run (text file) (cost path) u.1 u.2 = none) :
    ∃ pre s tail y v, path = pre ++ s :: tail ∧ Runs ss x pre y ∧
      run (text file) (cost pre) u.1 u.2 = some v ∧ Agrees v y ∧
      (∀ k ≤ cost pre, run (text file) k u.1 u.2 ≠ none) ∧
      s ∈ ss ∧ y.pc = s.pc ∧ Visible s y ∧ DE s.stmt y.frame ∧
      run (text file) s.cost v.1 v.2 = none :=
  generated_fault (fun _ => valid_of_chain ok) a h bad

end FormLang.Machine.OnlyFault
