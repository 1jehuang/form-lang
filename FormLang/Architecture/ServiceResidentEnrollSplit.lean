import FormLang.Architecture.ServiceResidentEnrollPlan
import FormLang.Architecture.ServiceResidentEnrollStream
import FormLang.Architecture.ServiceResidentNonce

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Traffic ServiceResident.Raw

/-- In the fixed 64-bit projection, separate a complete nonzero nonce from
    the subsequent header attempts, including interrupted or disabled enrollment. -/
theorem split {ram x f st d limit j xs tag p i k n ys u r}
    (rcpt : Receipt ram x f st d limit j xs tag)
    (a : Nonce.Report x p st d j xs tag i k n true ys u r) (nz : n ≠ 0) :
    ∃ h stop pass zs, good h ∧ h.nonce = n ∧
      Nonce.Result (Prime.arrive x p) u st d i k true 8 h.nonce r ∧
      Walk st k (payload h) stop pass zs ∧ Follows d 8 zs ∧ stop ≤ j ∧
      (∃ tail, xs = send Hello.bytes ++ receive (putLE 8 n) ++ zs ++ tail) ∧
      (pass = false ∨ h.enabled = 0 → stop = j ∧
        xs = send Hello.bytes ++ receive (putLE 8 n) ++ zs ∧ tag = .rejected) := by
  have read := a.read
  have size : ys.length = 8 := read.size
  rw [size] at read
  have src : Follows d 0 (receive (putLE 8 n)) := by
    simpa [Follows, receive_stream, putLE_length,
      List.take_of_length_le (Nat.le_of_eq (putLE_length 8 n))] using read.taken
  have walk := a.walk
  rw [all_ops a.walk] at walk
  obtain ⟨h, stop, pass, zs, valid, nonce, rest⟩ := plan rcpt a.greeting.walk walk src a.fit nz
  exact ⟨h, stop, pass, zs, valid, nonce, by rw [nonce]; exact read, rest⟩

#print axioms split
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
