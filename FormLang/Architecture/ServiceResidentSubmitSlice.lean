import FormLang.Architecture.ServiceResidentEnrollInput
import FormLang.Architecture.ServiceResidentNoncePoll
import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentPacked

/-! Successful RX slices in the fixed 64-bit resident projection. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResident.Raw (Follows)
open Traffic (receive Walk Poll)

variable {st d : Status} {i j r : Nat}

theorem count {xs : Bytes} (w : Walk st i (receive xs) j true (receive xs)) :
    i + xs.length ≤ j ∧ j - i ≤ 1000000 * xs.length := by
  induction xs generalizing i with
  | nil => cases w; simp
  | cons x xs ih =>
    simp only [receive, List.map_cons] at w
    cases w with
    | move poll tail =>
      obtain ⟨n, hn, step, _⟩ := Nonce.success poll
      obtain ⟨lo, hi⟩ := ih tail
      rw [List.length_cons]
      omega

theorem parts {a b : Bytes}
    (w : Walk st i (receive (a ++ b)) j true (receive (a ++ b)))
    (src : Follows d r (receive (a ++ b))) :
    ∃ k, i + a.length ≤ k ∧ k + b.length ≤ j ∧
      Walk st i (receive a) k true (receive a) ∧ Follows d r (receive a) ∧
      Walk st k (receive b) j true (receive b) ∧ Follows d (r + a.length) (receive b) := by
  have cut : receive (a ++ b) = receive a ++ receive b := List.map_append
  rw [cut] at w src
  rcases Enroll.partition w with ⟨bad, _⟩ | ⟨k, zs, front, back, eq⟩
  · contradiction
  have same := List.append_cancel_left eq
  subst zs
  obtain ⟨left, right⟩ := Enroll.split_input src
  exact ⟨k, (count front).1, (count back).1, front, left, back,
    by simpa [Traffic.receive_stream] using right⟩

#print axioms count
#print axioms parts

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
