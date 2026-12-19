import FormLang.Machine.Sites

namespace FormLang.Machine.Observable
open FormLang.Machine.Proc

def needs : Stmt → List Reg
  | .enter n _ => args.take n
  | .capture _ => [.ax]
  | _ => []

def Visible (s : Site) (x : Out) : Prop :=
  ∀ r ∈ needs s.stmt, ∃ w, x.outputs.lookup r = some w

def regs (x : Out) : Regs := fun r => (x.outputs.lookup r).getD 0

def eval (s : Site) (x : Out) := s.stmt.eval s.fall x.frame (regs x)

def Step (s : Site) (x y : Out) : Prop :=
  x.pc = s.pc ∧ Visible s x ∧ eval s x = some y

private theorem lookup_mem {l : List (Reg × Word)} {r : Reg} {w : Word}
    (h : l.lookup r = some w) : (r,w) ∈ l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases a with ⟨k,v⟩
    by_cases e : k = r
    · subst k; simp [List.lookup] at h; simp [h]
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,show (r == k) = false from beq_eq_false_iff_ne.mpr (Ne.symm e)] using h))

private theorem saved {a b : Regs} {rs : List Reg} (h : ∀ r ∈ rs, a r = b r)
    (f : Frame) (i : Nat) : saveArgs a f i rs = saveArgs b f i rs := by
  induction rs generalizing f i with
  | nil => rfl
  | cons r rs ih =>
    simp only [saveArgs, h r (by simp)]
    exact ih (fun k m => h k (List.mem_cons_of_mem _ m)) _ _

variable {s : Site} {x y : Out} {u v : Nat × CPU} {f : File} {base : Nat} {ss : List Site}

theorem independent (a : Agrees u x) (h : Visible s x) :
    eval s x = s.stmt.eval s.fall u.2.f u.2.r := by
  have e : ∀ r ∈ needs s.stmt, regs x r = u.2.r r := by
    intro r m
    obtain ⟨w, hw⟩ := h r m
    simp only [regs, hw, Option.getD_some]
    exact (a.2.2 r w (lookup_mem hw)).symm
  unfold eval
  rw [a.2.1]
  generalize s.stmt = st at e ⊢
  cases st <;> try rfl
  · exact congrArg (fun z => some (Out.mk s.fall z [])) (saved e _ _)
  · simp only [Stmt.eval, e .ax (by simp [needs])]

/-- Dynamic itinerary, not necessarily contiguous or free of repetitions. -/
inductive Runs (sites : List Site) : Out → List Site → Out → Prop where
  | nil (x : Out) : Runs sites x [] x
  | cons {s : Site} {x y z : Out} {path : List Site} : s ∈ sites → Step s x y → Runs sites y path z →
      Runs sites x (s :: path) z

def cost : List Site → Nat
  | [] => 0
  | s :: path => s.cost + cost path

theorem length_le_cost (path : List Site) : path.length ≤ cost path := by
  induction path with
  | nil => exact Nat.le_refl 0
  | cons s path ih =>
    have h : 0 < s.cost := positive s.stmt
    rw [List.length_cons, cost]
    omega

variable {path : List Site}

/-- Location and input availability only. A fault is permitted at any site. -/
def Ready (sites : List Site) (x : Out) : List Site → Prop
  | [] => True
  | s :: path => s ∈ sites ∧ x.pc = s.pc ∧ Visible s x ∧
      ∀ y, Step s x y → Ready sites y path

namespace Verified
variable {s : Site} {x y : Out} {u v : Nat × CPU} {code : Proc.Code} {ss : List Site}
variable (ok : ∀ s ∈ ss, verify code s.pc s.stmt = some s.fall)
include ok

theorem single_step (m : s ∈ ss) (a : Agrees u x) (h : Step s x y) :
    ∃ v, run code s.cost u.1 u.2 = some v ∧ Agrees v y := by
  rw [a.1,h.1]
  exact forward (ok s m) ((independent a h.2.1).symm.trans h.2.2)

theorem reflect_step (m : s ∈ ss) (a : Agrees u x) (p : u.1 = s.pc) (h : Visible s x)
    (r : run code s.cost u.1 u.2 = some v) : ∃ y, Step s x y ∧ Agrees v y := by
  rw [p] at r
  obtain ⟨y,e,b⟩ := backward (ok s m) r
  exact ⟨y,⟨a.1.symm.trans p,h,(independent a h).trans e⟩,b⟩

theorem fault (m : s ∈ ss) (a : Agrees u x) (p : u.1 = s.pc) (h : Visible s x) :
    run code s.cost u.1 u.2 = none ↔ eval s x = none := by
  rw [p, independent a h]
  exact fault_iff (ok s m)

variable {path : List Site}

theorem simulate (a : Agrees u x) (h : Runs ss x path y) :
    ∃ v, run code (cost path) u.1 u.2 = some v ∧ Agrees v y := by
  induction h generalizing u with
  | nil => exact ⟨u,rfl,a⟩
  | cons m step _ ih =>
    obtain ⟨w,r,b⟩ := Verified.single_step ok m a step
    rw [cost, run_add,r]
    exact ih b

theorem reflect_run (a : Agrees u x) (h : Ready ss x path)
    (r : run code (cost path) u.1 u.2 = some v) :
    ∃ y, Runs ss x path y ∧ Agrees v y := by
  induction path generalizing u x with
  | nil =>
    have e : u = v := Option.some.inj r
    exact ⟨x,.nil x,e ▸ a⟩
  | cons s path ih =>
    obtain ⟨m,p,vis,next⟩ := h
    rw [cost,run_add] at r
    obtain ⟨w,r₁,r₂⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨y,step,b⟩ := Verified.reflect_step ok m a (a.1.trans p) vis r₁
    obtain ⟨z,tail,c⟩ := ih b (next y step) r₂
    exact ⟨z,.cons m step tail,c⟩

/-- A failed ready itinerary reaches a verified site whose statement fails. -/
theorem reflect_failure (a : Agrees u x) (h : Ready ss x path)
    (r : run code (cost path) u.1 u.2 = none) :
    ∃ pre s post y w, path = pre ++ s :: post ∧ Runs ss x pre y ∧
      run code (cost pre) u.1 u.2 = some w ∧ Agrees w y ∧
      s ∈ ss ∧ y.pc = s.pc ∧ Visible s y ∧ eval s y = none := by
  induction path generalizing u x with
  | nil => contradiction
  | cons s path ih =>
    obtain ⟨m,p,vis,next⟩ := h
    rw [cost, run_add] at r
    cases e : run code s.cost u.1 u.2 with
    | none =>
      exact ⟨[],s,path,x,u,rfl,.nil x,rfl,a,m,p,vis,
        (Verified.fault ok m a (a.1.trans p) vis).mp e⟩
    | some v =>
      rw [e] at r
      obtain ⟨z,step,b⟩ := Verified.reflect_step ok m a (a.1.trans p) vis e
      obtain ⟨pre,t,post,y,w,eq,steps,exec,rest⟩ := ih b (next z step) r
      exact ⟨s :: pre,t,post,y,w,congrArg (List.cons s) eq,.cons m step steps,
        by rw [cost, run_add, e]; exact exec,rest⟩

end Verified

variable (ok : chain (text f) base ss = true)
include ok

theorem single_step (m : s ∈ ss) (a : Agrees u x) (h : Step s x y) :
    ∃ v, run (text f) s.cost u.1 u.2 = some v ∧ Agrees v y :=
  Verified.single_step (fun _ m => valid_of_chain ok m) m a h

theorem reflect_step (m : s ∈ ss) (a : Agrees u x) (p : u.1 = s.pc) (h : Visible s x)
    (r : run (text f) s.cost u.1 u.2 = some v) : ∃ y, Step s x y ∧ Agrees v y :=
  Verified.reflect_step (fun _ m => valid_of_chain ok m) m a p h r

theorem fault (m : s ∈ ss) (a : Agrees u x) (p : u.1 = s.pc) (h : Visible s x) :
    run (text f) s.cost u.1 u.2 = none ↔ eval s x = none :=
  Verified.fault (fun _ m => valid_of_chain ok m) m a p h

theorem simulate (a : Agrees u x) (h : Runs ss x path y) :
    ∃ v, run (text f) (cost path) u.1 u.2 = some v ∧ Agrees v y :=
  Verified.simulate (fun _ m => valid_of_chain ok m) a h

theorem reflect_run (a : Agrees u x) (h : Ready ss x path)
    (r : run (text f) (cost path) u.1 u.2 = some v) :
    ∃ y, Runs ss x path y ∧ Agrees v y :=
  Verified.reflect_run (fun _ m => valid_of_chain ok m) a h r

end FormLang.Machine.Observable
