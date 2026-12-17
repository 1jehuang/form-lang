import FormLang.Architecture.ServiceResidentExpirationOrigin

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

variable {ram : Bytes} {origin : XSt} {header : Sys.KResident.Header} {f : Controller.Inputs}
  {st data : ServicePilotWirePoll.Status} {old fresh : Sys.KResident.Review.Book}
  {bs : List Sys.KResident.Batch} {rows : List Circulate.Row} {legs : List Roundtrip.Leg}
  {i : Nat} {row : Circulate.Row} {grant : Sys.KServiceRecovery.Job}

theorem skip (auth : Conform.Authorized ram origin header f st data old fresh bs
    (Bootstrap.log rows legs) i row.entry row grant) (cancel : grant.q.cancel = true) :
    ServiceResidentCalls.work row.entry = none ∧ row.report.service = 0 ∧
    Resume.bill row.entry = 681 ∧ row.entry.response = .cancelled ∧
    grant.after.fuel = grant.a.fuel ∧ grant.after.epoch = grant.a.epoch + 1 := by
  obtain ⟨_, attempt⟩ := auth.observed.attempt
  obtain ⟨choice, response⟩ := auth.cancelled cancel
  obtain ⟨billed, _, bypass, _⟩ := attempt.job.limits
  obtain ⟨zero, delay⟩ := bypass (by simp [choice])
  obtain ⟨fuel, epoch, _⟩ := grant.debited
  refine ⟨(Interrupt.zero attempt.job).mpr zero, zero, ?_, response, ?_, ?_⟩
  · rw [Resume.bill, ← billed, zero, Resume.writing, delay, Nat.zero_add, Nat.zero_add]
  · simpa [Sys.KServiceRecovery.price, cancel] using fuel
  · rw [epoch, grant.ready.1]

#print axioms skip

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
