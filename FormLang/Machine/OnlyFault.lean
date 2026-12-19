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
theorem first_fault {file : File} {base : Nat} {ss path : List Site}
    {u : Nat × CPU} {x : Out} (ok : chain (text file) base ss = true)
    (a : Agrees u x) (h : Ready ss x path)
    (bad : run (text file) (cost path) u.1 u.2 = none) :
    ∃ pre s tail y v, path = pre ++ s :: tail ∧ Runs ss x pre y ∧
      run (text file) (cost pre) u.1 u.2 = some v ∧ Agrees v y ∧
      (∀ k ≤ cost pre, run (text file) k u.1 u.2 ≠ none) ∧
      s ∈ ss ∧ y.pc = s.pc ∧ Visible s y ∧ DE s.stmt y.frame ∧
      run (text file) s.cost v.1 v.2 = none := by
  induction path generalizing u x with
  | nil => contradiction
  | cons s path ih =>
    obtain ⟨m,p,vis,next⟩ := h
    cases r : run (text file) s.cost u.1 u.2 with
    | none =>
      have e := (fault ok m a (a.1.trans p) vis).mp r
      have start : run (text file) (cost []) u.1 u.2 = some u := rfl
      exact ⟨[],s,path,x,u,rfl,.nil x,start,a,earlier start,m,p,vis,
        (eval_none_iff s.stmt s.fall x.frame (Observable.regs x)).mp e,r⟩
    | some w =>
      obtain ⟨y,step,b⟩ := reflect_step ok m a (a.1.trans p) vis r
      rw [cost,run_add,r,Option.bind_some] at bad
      obtain ⟨pre,t,tail,z,v,eq,runs,success,agree,_,rest⟩ := ih b (next y step) bad
      have full : run (text file) (cost (s :: pre)) u.1 u.2 = some v := by
        rw [cost,run_add,r]; exact success
      exact ⟨s :: pre,t,tail,z,v,congrArg (List.cons s) eq,.cons m step runs,
        full,agree,earlier full,rest⟩

end FormLang.Machine.OnlyFault
