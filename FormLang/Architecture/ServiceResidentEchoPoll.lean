import FormLang.Architecture.ServiceResidentEchoReceive

/-! Receive polling costs in the fixed 64-bit resident projection. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

def delay (i j : Nat) := if i+1 < j then 3 else 0

def span (st : Status) (i j : Nat) (ok : Bool) :=
  (if ok then 8*(j-i)-2 else if st (j-1) &&& 0x1e = 0 then 8*(j-i) else 8*(j-i)-4) + delay i j

private theorem attempts {st i j v ok} (p : Traffic.Poll st i (.rx v) j ok) :
    i < j ∧ j ≤ i+1000000 := by
  cases ok with
  | true =>
    obtain ⟨n, hn, hj, _⟩ := Nonce.success p
    omega
  | false =>
    rcases Nonce.failure p with ⟨hj, _⟩ | ⟨n, hn, hj, _⟩ <;> omega

theorem span_bound {st i j v ok} (p : Traffic.Poll st i (.rx v) j ok) :
    i < j ∧ j ≤ i+1000000 ∧ delay i j ≤ 3 ∧
    (if ok then span st i j ok + 2 = 8*(j-i) + delay i j
     else 4 ≤ span st i j ok ∧ span st i j ok ≤ 8*(j-i) + delay i j) := by
  obtain ⟨lo, hi⟩ := attempts p
  refine ⟨lo, hi, ?_, ?_⟩
  · unfold delay
    split <;> decide
  · unfold span
    split <;> first | omega | split <;> omega

theorem inline_bound {st i j v ok} (p : Traffic.Poll st i (.rx v) j ok) :
    i < j ∧ j ≤ i+1000000 ∧ 7 ≤ Transmit.pulse st i j ok ∧
    Transmit.pulse st i j ok ≤ 8*(j-i)+2 := by
  obtain ⟨lo, hi⟩ := attempts p
  refine ⟨lo, hi, ?_⟩
  unfold Transmit.pulse
  split <;> first | omega | split <;> omega

#print axioms span_bound
#print axioms inline_bound

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
