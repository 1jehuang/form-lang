import FormLang.Architecture.ServiceResidentPrime
import FormLang.Architecture.ServiceResidentRawEarly

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked Sys.KResident ServiceResident.Raw

/-- Even on the eighth byte, a zero nonce exits before stack allocation. -/
theorem rejected_mem {x p} (set : Prime.Setup x p) (n c : Nat) (bound : c ≤ 8)
    (stop : c < 8 ∨ n = 0) :
    (rejectedHeader x n (7+c)).m.mem =
      (write (Prime.arrive x p) 0x11b408 ((putLE 8 n).take c)).m.mem := by
  have early : initial n (7+c) < 15 := by
    unfold initial
    split <;> omega
  simp only [rejectedHeader, ServiceResident.Abort.Early.unwind,
    ServiceResident.Abort.Early.reserve, ite_eq_left early, set.initial,
    Nat.add_sub_cancel_left, ServiceResident.Abort.HeaderWrite.receive,
    ite_eq_left (show c ≤ 10 by omega), Nat.sub_eq_zero_of_le bound, List.take_zero]
  rfl

/-- Every byte of the prefix lands in one aligned packed cell. -/
theorem outside (x : XSt) {bs : List UInt8} (le : bs.length ≤ 8) (a : Nat)
    (ne : a ≠ 0x11b408) : (write x 0x11b408 bs).m.mem a = x.m.mem a := by
  apply write_frame
  intro q lo hi
  unfold cell
  omega

#print axioms rejected_mem
#print axioms outside
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
