import FormLang.Architecture.ServiceResidentExpirationShutdown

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

variable {ram : Bytes} {origin : XSt} {st data : ServicePilotWirePoll.Status}
  {pulses : List ServiceResidentBus.Pulse} {header : Sys.KResident.Header} {i : Nat}
  {f : Controller.Inputs} {rows : List Circulate.Row} {legs : List Roundtrip.Leg}
  {row : Circulate.Row} {old fresh : Sys.KResident.Review.Book} {bs : List Sys.KResident.Batch}
  {grant : Sys.KServiceRecovery.Job} {replies : List Hardware.ServiceDma.Reply}

/-- Before erasure the payer retains its debit, the restored serial still names
    the preceding response, and every other account retains its input balance. -/
theorem retained {stop : XSt}
    (auth : Conform.Authorized ram origin header f st data old fresh bs
      (Bootstrap.log rows legs) i row.entry row grant)
    (endAt : Shutdown ram pulses replies header.nonce row.entry row.report stop) :
    Admission.account Admission.bankLayout stop row.entry.frame.owner = grant.after ∧
    (ServicePilotRestoreRaw.raw stop row.report.target.cpu.m.mem).m.mem 0x11b400 = i ∧
    ∀ j, j < 16 → j ≠ row.entry.frame.owner →
      Admission.account Admission.bankLayout stop j = Admission.account Admission.bankLayout row.input j := by
  obtain ⟨_, a⟩ := auth.observed.attempt
  refine ⟨endAt.atRefusal.owner.trans auth.post,
    (Nat.succ.inj (endAt.atRestore.serial.trans a.number)).trans (Nat.zero_add i), ?_⟩
  intro j hj ne
  exact (endAt.atRefusal.bank j hj).trans ((a.job.settled.entered.1 j hj).symm.trans
    (Conform.unrelated auth.observed j hj ne).2.1)

#print axioms retained

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
