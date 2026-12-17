import FormLang.Architecture.ServiceResidentExpirationAtSession
import FormLang.Architecture.ServiceResidentExpirationMatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)
variable {ram : Bytes} {origin bootCpu : XSt} {plan : ServicePilotProbeBoot.Plan}
  {ie : Bool} {st data : ServicePilotWirePoll.Status} {irq : Mask.Supply} {pulses : List ServiceResidentBus.Pulse}
  {v s t : Enroll.S} {header : Sys.KResident.Header} {batch : Sys.KResident.Batch} {j i : Nat}
  {f : Controller.Inputs} {rows : List Circulate.Row} {last : Circulate.End} {legs : List Roundtrip.Leg}
  {dst : Roundtrip.Result} {row : Circulate.Row} {req : Request}
variable {old fresh : Sys.KResident.Review.Book} {visits : List Sys.KResident.Review.Exchange}
  {bs : List Sys.KResident.Batch} {state : Sys.KResident.State} {tape : Sys.KResident.Stream.Trace}
  {grant : Sys.KServiceRecovery.Job} {replies : List Hardware.ServiceDma.Reply}

/-- Locate the actual published CPU, retaining the ledger across every
NEXT. Equality of entries alone need not identify a row. -/
theorem occurrence (run : Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst)
    (hit : (Fence.published rows legs)[i]? = some row) :
    Bootstrap.Occurrence ram origin header f st data 0 (Sys.KResident.bank header.accounts)
      (Bootstrap.log rows legs) i row.entry row := by
  unfold Fence.published at hit
  by_cases lt : i < rows.length
  · rw [List.getElem?_append_left lt] at hit
    have seen := at_batch run.first (u := Sys.KResident.bank header.accounts) (fun _ _ => rfl) hit
    exact seen.left (by simpa using lt) (Roundtrip.records legs)
  have le := Nat.le_of_not_lt lt
  rw [List.getElem?_append_right le] at hit
  cases run.rest with
  | refused => simp at hit
  | drained debit agree later =>
    have joined := (at_session later agree hit).right debit
    rw [List.length_map,Nat.add_sub_of_le le] at joined
    exact joined

theorem reviewed (run : Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst)
    (hit : (Fence.published rows legs)[i]? = some row)
    (cert : Conform.Receipt header old visits state fresh bs tape data (Bootstrap.log rows legs) dst) :
    ∃ grant, Conform.Authorized ram origin header f st data old fresh bs (Bootstrap.log rows legs) i row.entry row grant := by
  have mapped : (Fence.published rows legs).map Circulate.Row.entry = Bootstrap.log rows legs := by
    rw [Fence.published, List.map_append, List.map_flatMap]
    rfl
  apply match_row (occurrence run hit) _ cert
  rw [← mapped, List.getElem?_map, hit]
  rfl

#print axioms occurrence
#print axioms reviewed

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
