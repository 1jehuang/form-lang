import FormLang.Architecture.ServiceResidentPrimeDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime
open Backend.X64

def Allowed (a : Nat) := a = 0x11b018 ∨ (Scheduler.GP a ∧ a % 8 = 0)

def Keeps (m n : Mem) := ∀ a, ¬Allowed a → n a = m a

theorem Keeps.refl (m : Mem) : Keeps m m := fun _ _ => rfl

theorem Keeps.trans {m n r : Mem} (l : Keeps m n) (h : Keeps n r) : Keeps m r :=
  fun a ha => (h a ha).trans (l a ha)

theorem Keeps.store (m : Mem) {a : Nat} (ok : Allowed a) (v : Nat) :
    Keeps m (X86.upd m a v) := by
  intro b hb
  have ne : b ≠ a := fun e => hb (e.symm ▸ ok)
  simp [X86.upd, ne]

private theorem keepsBlock {m n : Mem} (p : Keeps m n) (base len : Nat)
    (away : ∀ j : Fin len, ¬Allowed (base + j.val - (base + j.val) % 8)) :
    ServiceLoader.block (image n) base len = ServiceLoader.block (image m) base len := by
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext j
  unfold image
  rw [p _ (away j)]

theorem Keeps.text {m n : Mem} (p : Keeps m n) (t : Text (image m)) : Text (image n) := by
  constructor
  · exact (keepsBlock p 0x1003d5 5 (by intro j; unfold Allowed Scheduler.GP; omega)).trans t.call
  · exact (keepsBlock p 0x11e160 130 (by intro j; unfold Allowed Scheduler.GP; omega)).trans t.entry

theorem clear_keeps (m : Mem) (i : Nat) (hi : i ≤ 256) : Keeps m (cleared m i) := by
  induction i with
  | zero => exact Keeps.refl m
  | succ k ih =>
    rw [cleared]
    refine ((ih (by omega)).trans (Keeps.store _ ?_ 0)).trans (Keeps.store _ ?_ 0)
    all_goals right; unfold Scheduler.GP; omega

theorem link_keeps (m : Mem) (i : Nat) (hi : i ≤ 16) : Keeps m (linked m i) := by
  induction i with
  | zero =>
    rw [linked]
    refine (clear_keeps m 256 (Nat.le_refl _)).trans (Keeps.store _ ?_ 124)
    right; unfold Scheduler.GP; omega
  | succ k ih =>
    rw [linked]
    refine (ih (by omega)).trans (Keeps.store _ ?_ _)
    right; unfold Scheduler.GP; omega

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
