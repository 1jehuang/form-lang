import FormLang.Architecture.ServiceResidentEnrollInput
import FormLang.Architecture.ServiceResidentNoncePoll

/-! RX inversion in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open ServiceResident.Raw (Follows)
open Traffic (receive Walk Poll)

variable {st d : Status} {i j r : Nat}

theorem uncons {v : UInt8} {xs : Bytes}
    (w : Walk st i (receive (v::xs)) j true (receive (v::xs)))
    (src : Follows d r (receive (v::xs))) :
    ∃ k, i < k ∧ Poll st i (.rx v) k true ∧ d r = v ∧
      Walk st k (receive xs) j true (receive xs) ∧ Follows d (r+1) (receive xs) := by
  change Walk st i (.rx v :: receive xs) j true (.rx v :: receive xs) at w
  obtain ⟨byte, rest⟩ := Enroll.first_byte (b := v) (xs := receive xs) src
  cases w with
  | move p tail => exact ⟨_, (ServiceResident.Abort.bounds rfl p).1, p, byte, tail, rest⟩

theorem lengths {bs : Bytes}
    (w : Walk st i (receive (putPacket bs)) j true (receive (putPacket bs)))
    (src : Follows d r (receive (putPacket bs))) :
    ∃ k l, i < k ∧ k < l ∧ Poll st i (.rx (UInt8.ofNat bs.length)) k true ∧
      Poll st k (.rx (UInt8.ofNat (bs.length/256))) l true ∧
      d r = UInt8.ofNat bs.length ∧ d (r+1) = UInt8.ofNat (bs.length/256) ∧
      Walk st l (receive bs) j true (receive bs) ∧ Follows d (r+2) (receive bs) := by
  obtain ⟨k, ik, p, lo, tail, rest⟩ := uncons (v := UInt8.ofNat bs.length)
    (xs := UInt8.ofNat (bs.length/256) :: bs) w src
  obtain ⟨l, kl, q, hi, body, data⟩ := uncons tail rest
  exact ⟨k, l, ik, kl, p, q, lo, hi, body, data⟩

#print axioms uncons
#print axioms lengths

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
