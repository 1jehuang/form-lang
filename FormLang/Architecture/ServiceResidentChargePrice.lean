import FormLang.Architecture.ServiceResidentChargeState
import FormLang.Architecture.ServiceResidentOwner

namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

variable {ram : BootByteWalk.Bytes} {x v : XSt} {h : Header} {es : List Entry}

/-- Owner totals and bounds for the counted guest slices at this resident cut. -/
theorem Snapshot.price_exact (p : Snapshot ram x h es v) :
    let k := (es.map billed).sum
    k = ((List.range 16).map fun i => (charges i es).sum).sum ∧
    4163*ServicePilotRecurring.counter v ≤ k ∧
    k ≤ 4164*ServicePilotRecurring.counter v + 50*(es.map Entry.charge).sum ∧
    k ≤ 16960*ServicePilotRecurring.counter v := by
  dsimp only
  rw [billed_total, p.numbered.2.2, ← ServiceResidentCalls.charged es]
  refine ⟨ServiceResident.partition (fun e he => (p.channels e he).1), subtotal_bounds _ ?_⟩
  intro q hq
  obtain ⟨e, _, job⟩ := List.mem_filterMap.mp hq
  unfold ServiceResidentCalls.work at job
  split at job
  · exact (Sys.KServiceSession.Frame.bounds job).2.1.2
  · contradiction

#print axioms Snapshot.price_exact
end FormLang.Architecture.ServiceResident.Charge
