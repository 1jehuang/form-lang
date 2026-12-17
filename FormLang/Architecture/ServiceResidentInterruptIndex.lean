import FormLang.Architecture.ServiceResidentInterruptTrack

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotTickPoint (Point Inactive)
variable {ram : Bytes} {origin bootCpu : XSt} {plan : ServicePilotProbeBoot.Plan}
  {ie : Bool} {st data : ServicePilotWirePoll.Status} {irq : Mask.Supply} {pulses : List ServiceResidentBus.Pulse}
  {v s t : Enroll.S} {header : Sys.KResident.Header} {batch : Sys.KResident.Batch} {j i : Nat}
  {f : Controller.Inputs} {rows : List Circulate.Row} {last : Circulate.End} {legs : List Roundtrip.Leg}
  {dst : Roundtrip.Result} {row : Circulate.Row} {req : Request}

/-- Keep the published row's own attempt. Only its entry number is needed
from the indexed log occurrence, whose row may be different. -/
theorem indexed
    (run : Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst)
    (hit : (Fence.published rows legs)[i]? = some row) :
    Fence.Checkpoint (Enroll.machine v) row ∧
      ∃ bank tail, Circulate.Attempt ram origin header f st data i bank tail row := by
  obtain ⟨check, k, bank, tail, actual⟩ := Fence.record run (List.mem_of_getElem? hit)
  have mapped : (Fence.published rows legs).map Circulate.Row.entry = Bootstrap.log rows legs := by
    rw [Fence.published, List.map_append, List.map_flatMap]
    rfl
  have entry : (Bootstrap.log rows legs)[i]? = some row.entry := by
    rw [← mapped, List.getElem?_map, hit]
    rfl
  obtain ⟨_, occ⟩ := run.atIndex entry
  obtain ⟨_, other⟩ := occ.attempt
  have num := other.number
  rw [occ.record, Nat.zero_add] at num
  have eq : k = i := Nat.add_right_cancel (actual.number.symm.trans num)
  subst k
  exact ⟨check, bank, tail, actual⟩

#print axioms indexed

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
