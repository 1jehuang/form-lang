import FormLang.Architecture.ServiceResidentFulfillSupply

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)

variable {st : Status} {i j : Nat} {ops : List Op}

theorem walk_again {alt : Status} (ok : Walk st i ops j true ops)
    (same : ∀ k, i ≤ k → k < j → alt k = st k) : Walk alt i ops j true ops := by
  obtain ⟨D, env⟩ := Traffic.success_iff.mp ok
  refine Traffic.success_iff.mpr ⟨D, ?_⟩
  clear ok
  induction env with
  | done => exact .done _
  | @cons i n j op ops within miss hit tail ih =>
    have bound := (tail.progress (Nat.le_refl _)).2.1
    refine .cons within ?_ ?_ (ih fun k lo hi => same k (by omega) hi)
    · intro k lt
      rw [same (i+k) (by omega) (by omega)]
      exact miss k lt
    · unfold Traffic.Ready
      rw [same (i+n) (by omega) (by omega)]
      exact hit

theorem poll_again {alt : Status} {op : Op} (hit : Poll st i op j true)
    (same : ∀ k, i ≤ k → k < j → alt k = st k) : Poll alt i op j true := by
  cases walk_again (.move hit (.done j)) same with
  | move good tail => cases tail; exact good

#print axioms poll_again
#print axioms walk_again
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
