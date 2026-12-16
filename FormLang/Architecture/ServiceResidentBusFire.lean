import FormLang.Architecture.ServiceResidentBusRun
import FormLang.Architecture.ServiceResidentBusRegion

/-! A CPU pulse with the current contents of its memory is exactly the old
step at the same history. This holds even for a missing operand, a malformed
PC, and attempts to step after OUT. No history is normalized by the runner. -/
namespace FormLang.Architecture.ServiceResidentBus
open BootByteWalk (Bytes)

open ServiceResidentWipe.Scrub

/-- Two memory images can disagree on all table and exterior bytes. -/
def Stable (m n : Bytes) : Prop := ∀ a, Safe a → n a = m a

theorem Stable.symm {m n} (h : Stable m n) : Stable n m := fun a hp => (h a hp).symm

theorem Stable.sample_eq {m n} (h : Stable m n) (f : Sense) (ws : List Nat)
    (a : Nat) (ok : ∀ p, a ≤ p → p < a+8 → ServiceResidentWipe.Scanned p) :
    reader f n ws a = reader f m ws a := by
  apply congrArg (f a)
  apply ServiceResidentDma.read_eq
  intro p lo hi
  rw [ram, ram, ServiceResidentWipe.erase_exact, ServiceResidentWipe.erase_exact,
    h p (safe_read (ok p lo hi))]

theorem option_ext {α : Type} {x y : Option α} (eq : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x with
  | some a => exact ((eq a).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some a => exact (eq a).mpr rfl

theorem fire_eq (m : Bytes) (f : Sense) (s : S) :
    fire f s (ram m s.stores) = (step (ram m) (reader f m) s).map
      fun u => (u,ram m u.stores) := by
  unfold fire step
  cases fe : fetch (ram m s.stores) s.pc with
  | none => rfl
  | some pair =>
    obtain ⟨op,len⟩ := pair
    have same : act (fun _ => sample f (ram m s.stores)) op len s = act (reader f m) op len s := by
      apply option_ext
      intro u
      exact ⟨fun h => transfer h (fun _ _ => rfl), fun h => transfer h (fun _ _ => rfl)⟩
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [same]
    cases a : act (reader f m) op len s with
    | none => rfl
    | some u =>
      rw [apply_delta a m]
      rfl

#print axioms Stable.sample_eq
#print axioms fire_eq
end FormLang.Architecture.ServiceResidentBus
