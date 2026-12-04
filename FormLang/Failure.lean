import FormLang.Core

/-!
# Failures are specified outcomes, never crashes

An interface with failures: each operation either continues with a new state or
stops with an error value, and in both cases reports its exact cost. A
specification names which errors are allowed (for example `outOfMemory`). If
every operation only produces allowed errors, then every program does: panics
outside the spec are unreachable, and running out of memory is an outcome.
-/

namespace FormLang
variable {R : Type}

inductive Out (Err St : Type) where
  | ok  : St → Out Err St
  | err : Err → Out Err St

structure FIface (R : Type) where
  Op : Type
  St : Type
  Err : Type
  step : Op → St → Out Err St × Cost R

namespace FIface
variable (I : FIface R)

def seqF (f g : I.St → Out I.Err I.St × Cost R) (s : I.St) : Out I.Err I.St × Cost R :=
  match f s with
  | (.ok s', c) => let r := g s'; (r.1, c + r.2)
  | (.err e, c) => (.err e, c)

def iterF (f : I.St → Out I.Err I.St × Cost R) : Nat → I.St → Out I.Err I.St × Cost R
  | 0, s => (.ok s, 0)
  | n + 1, s => I.seqF f (iterF f n) s

def exec : Prog I.Op I.St → I.St → Out I.Err I.St × Cost R
  | .op o, s => I.step o s
  | .skip, s => (.ok s, 0)
  | .seq p q, s => I.seqF (exec p) (exec q) s
  | .ite c p q, s => if c s then exec p s else exec q s
  | .rep n p, s => iterF I (exec p) n s

/-- Only errors satisfying `allowed` can occur. -/
def OnlyAllowed (allowed : I.Err → Prop) (f : I.St → Out I.Err I.St × Cost R) : Prop :=
  ∀ s e, (f s).1 = .err e → allowed e

variable {I}

theorem seqF_allowed {allowed : I.Err → Prop} {f g : I.St → Out I.Err I.St × Cost R}
    (hf : OnlyAllowed I allowed f) (hg : OnlyAllowed I allowed g) :
    OnlyAllowed I allowed (I.seqF f g) := by
  intro s e h
  unfold seqF at h
  cases hfs : f s with
  | mk o c =>
    cases o with
    | ok s' => rw [hfs] at h; exact hg s' e h
    | err e' => rw [hfs] at h; cases h; exact hf s e (by rw [hfs])

theorem iterF_allowed {allowed : I.Err → Prop} {f : I.St → Out I.Err I.St × Cost R}
    (hf : OnlyAllowed I allowed f) : ∀ n, OnlyAllowed I allowed (iterF I f n)
  | 0 => fun _ _ h => nomatch h
  | n + 1 => seqF_allowed hf (iterF_allowed hf n)

/-- **No unspecified failures.** If every operation fails only in allowed ways,
every program does. -/
theorem exec_allowed {allowed : I.Err → Prop} (h : ∀ o, OnlyAllowed I allowed (I.step o)) :
    ∀ P, OnlyAllowed I allowed (I.exec P) := by
  intro P
  induction P with
  | op o => exact h o
  | skip => intro _ _ h; nomatch h
  | seq p q hp hq => exact seqF_allowed hp hq
  | ite c p q hp hq =>
    intro s e he; simp only [exec] at he
    cases hc : c s <;> rw [hc] at he
    · exact hq s e he
    · exact hp s e he
  | rep n p hp => exact iterF_allowed hp n

/-- A program with no failing operations never fails at all. -/
theorem exec_never_fails (h : ∀ o, OnlyAllowed I (fun _ => False) (I.step o)) (P) (s e) :
    (I.exec P s).1 ≠ .err e := fun he => exec_allowed h P s e he

end FIface

/-! ## Out of memory as a specified outcome -/

namespace OOM

inductive Res where | alloc deriving DecidableEq
inductive Err where | outOfMemory

/-- A bounded allocator: state is bytes in use; capacity `cap`. -/
def Alloc (cap : Nat) : FIface Res where
  Op := Nat
  St := Nat
  Err := Err
  step n used :=
    if used + n ≤ cap then (.ok (used + n), ⟨fun _ => 1⟩) else (.err .outOfMemory, ⟨fun _ => 1⟩)

/-- Every allocation program either succeeds or reports `outOfMemory`. -/
theorem alloc_total (cap : Nat) :
    ∀ P, FIface.OnlyAllowed (Alloc cap) (fun e => e = .outOfMemory) ((Alloc cap).exec P) :=
  FIface.exec_allowed fun n used e h => by cases e; rfl

/-- Budgets hold: a successful run never exceeds capacity. -/
theorem alloc_within_cap (cap : Nat) (n used u : Nat) (_h : used ≤ cap)
    (hs : ((Alloc cap).step n used).1 = .ok u) : u ≤ cap := by
  simp only [Alloc] at hs
  split at hs
  · cases hs; assumption
  · cases hs

end OOM
end FormLang
