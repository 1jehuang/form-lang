import FormLang.Architecture.ServiceResidentSharedDefs
import FormLang.Architecture.ServicePlatformInitBytes

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open ServiceResidentBus BootByteWalk

theorem aligned (a : Nat) : Safe (a - a%8) ↔ Safe a := by
  unfold Safe ServiceResidentDma.reserved ServicePilotDenied.TableByte
  refine and_congr (by omega) (forall_congr' fun t => not_congr ?_)
  omega

theorem image (m : Bytes) (p : Prime.Mem) : Prime.image (fill m p) = blend (Prime.image p) m := by
  funext a
  unfold blend
  by_cases h : Safe a
  · rw [ite_eq_left h, Prime.image, fill_safe _ _ _ ((aligned a).mpr h)]
    rfl
  · rw [ite_eq_right h]
    let x := ServicePlatformInitInput.input m
    refine ServicePlatformInitBytes.readback m {x with m := {x.m with mem := fill m p}} a ?_
    change fill m p (a - a%8) = word m (a - a%8)
    exact ite_eq_right (not_or_intro (mt (aligned a).mp h) (by omega))

private theorem fill_twice (m n : Bytes) (p : Prime.Mem) : fill m (fill n p) = fill m p := by
  funext a
  unfold fill
  split <;> rfl

theorem twice (m n : Bytes) (v : State) : install m (install n v) = install m v := by
  cases v with
  | prior h => cases h <;> simp only [install, prior, setup, fill_twice]
  | intake | refusal => simp only [install, setup, input, backing, fill_twice]

#print axioms aligned
#print axioms image
#print axioms twice
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
