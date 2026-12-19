import FormLang.Machine.Decode
import FormLang.Machine.ProcArith
import FormLang.Machine.ProcFrames
import FormLang.Machine.ProcMoves

/-! A successful check certifies a whole statement for every starting frame,
including exceptions. The execution on the left is driven solely by bytes.
The source contributes neither a decoder oracle nor a branch oracle. -/
namespace FormLang.Machine.Proc

theorem lower_correct (s : Stmt) : Implements (lower s) s := by
  cases s with
  | enter => apply enter_correct
  | assign => apply assign_correct
  | binary => apply binary_correct
  | addr => apply addr_correct
  | load => apply load_correct
  | store => apply store_correct
  | jump => apply jump_correct
  | branch => apply branch_correct
  | call => apply call_correct
  | capture => apply capture_correct
  | leave => apply leave_correct

def Block.cost (b : Block) := b.body.length + if b.tail.isSome then 1 else 0

def one (code : Code) (p : Nat) (i : Decoded) : Option Nat := do
  let (j, q) ← code.fetch p
  if i = j then some q else none

theorem one_eq {code p i q} : one code p i = some q ↔ code.fetch p = some (i,q) := by
  cases e : code.fetch p with
  | none => simp [one, e]
  | some pair =>
    rcases pair with ⟨j,r⟩
    by_cases h : i = j
    · simp [one, e, h]
    · simp [one, e, h, Ne.symm h]

def check (code : Code) (tail : Option Ctrl) (p : Nat) : List Ins → Option Nat
  | [] => match tail with
    | some c => one code p (.transfer c)
    | none => some p
  | x::xs => (one code p (.plain x)).bind fun q => check code tail q xs

def verify (code : Code) (pc : Nat) (s : Stmt) : Option Nat :=
  check code (lower s).tail pc (lower s).body

variable {code : Code} {p q : Nat} {xs : List Ins} {tail : Option Ctrl}

theorem check_bounds (h : check code tail p xs = some q) :
    p + (Block.mk xs tail).cost ≤ q ∧ q ≤ p + (Block.mk xs tail).cost * 15 := by
  induction xs generalizing p with
  | nil =>
    cases tail with
    | none => simp [check] at h; simp [Block.cost,h]
    | some c =>
      have := Code.bounded (one_eq.mp (show one code p (.transfer c) = some q from h))
      simp [Block.cost]; omega
  | cons i is ih =>
    obtain ⟨r, a, b⟩ := Option.bind_eq_some_iff.mp h
    have := Code.bounded (one_eq.mp a)
    have hi := ih b
    simp only [Block.cost,List.length_cons] at hi ⊢
    omega

theorem check_sound (h : check code tail p xs = some q) (t : CPU) :
    run code (Block.mk xs tail).cost p t = (Block.mk xs tail).run q t := by
  induction xs generalizing p t with
  | nil =>
    cases tail with
    | none => cases (show some p = some q from h); rfl
    | some c =>
      have f := one_eq.mp (show one code p (.transfer c) = some q from h)
      change (tick code p t).bind _ = _
      simp [tick, f, run, Block.run, sweep]
  | cons i is ih =>
    obtain ⟨r, a, b⟩ := Option.bind_eq_some_iff.mp h
    have f := one_eq.mp a
    have len : (Block.mk (i::is) tail).cost = (Block.mk is tail).cost + 1 := by
      simp [Block.cost, Nat.add_right_comm]
    rw [len, run]
    cases e : i.exec t with
    | none => simp [tick, f, e, Block.run, sweep]
    | some u =>
      simp [tick, f, e, ih b u, Block.run, sweep]

theorem positive (s : Stmt) : 0 < (lower s).cost := by
  cases s <;> simp [lower,Block.cost]

theorem advances {s} (h : verify code p s = some q) : p < q := by
  have bound : p + (lower s).cost ≤ q := (check_bounds h).1
  have := positive s
  omega

theorem refine {s} (h : verify code p s = some q) (t : CPU) :
    Option.Rel Agrees (run code (lower s).cost p t) (s.eval q t.f t.r) := by
  rw [check_sound h]
  exact lower_correct s q t

theorem forward {s t o} (h : verify code p s = some q) (step : s.eval q t.f t.r = some o) :
    ∃ v, run code (lower s).cost p t = some v ∧ Agrees v o := by
  have r := refine h t
  rw [step] at r
  generalize run code (lower s).cost p t = x at *
  cases r with | some h => exact ⟨_, rfl, h⟩

theorem backward {s t v} (h : verify code p s = some q)
    (step : run code (lower s).cost p t = some v) :
    ∃ o, s.eval q t.f t.r = some o ∧ Agrees v o := by
  have r := refine h t
  rw [step] at r
  generalize s.eval q t.f t.r = x at *
  cases r with | some h => exact ⟨_, rfl, h⟩

theorem fault_iff {s t} (h : verify code p s = some q) :
    run code (lower s).cost p t = none ↔ s.eval q t.f t.r = none := by
  have r := refine h t
  generalize run code (lower s).cost p t = x at *
  generalize s.eval q t.f t.r = y at *
  cases r <;> simp

theorem run_add (code : Code) (n m p : Nat) (t : CPU) :
    run code (n+m) p t = (run code n p t).bind fun u => run code m u.1 u.2 := by
  induction n generalizing p t with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add, run, run, Option.bind_assoc]
    exact congrArg (Option.bind (tick code p t)) (funext fun v => ih v.1 v.2)

end FormLang.Machine.Proc
