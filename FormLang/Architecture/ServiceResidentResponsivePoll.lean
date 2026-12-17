import FormLang.Architecture.ServiceResidentResponsiveInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source Run log Endpoint Released)

theorem low {st cap i v j ok} (w : Window st cap)
    (p : Traffic.Poll st i (.idle v) j ok) : j ≤ i + cap + 1 := by
  have quietRun : ∃ n, j = i+n+1 ∧ Traffic.Quiet st false i n := by
    cases ok with
    | false =>
      obtain ⟨n, e, q, _⟩ := Mask.low_bad p
      exact ⟨n, e, q⟩
    | true =>
      obtain ⟨n, e, q, _⟩ := Mask.low_ok p
      exact ⟨n, e, q⟩
  obtain ⟨n, rfl, q⟩ := quietRun
  have bound : n ≤ cap := Nat.le_of_not_gt fun h =>
    w i fun k hk => q k (Nat.lt_of_lt_of_le hk h)
  exact Nat.succ_le_succ (Nat.add_le_add_left bound i)

theorem high {st i v j ok} (p : Traffic.Poll st i (.rx v) j ok) : j ≤ i + 1000000 := by
  change ServicePilotSerial.transfer st false i 1000000 = (j, ok) at p
  have bound := ServicePilotSerial.budget st false i 1000000
  rw [p] at bound
  exact bound

#print axioms low
#print axioms high

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
