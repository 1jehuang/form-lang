import FormLang.Architecture.ServiceResidentExpirationExecution
import FormLang.Architecture.ServiceResidentExpirationSkip
import FormLang.Architecture.ServiceResidentExpirationCost
import FormLang.Architecture.ServiceResidentExpirationBalances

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

/-- The cost from decision through local answer, excluding selection and
wire delays. A cancellation publishes but has no charged guest step. -/
structure Terms (ram : Bytes) (pulses : List ServiceResidentBus.Pulse)
    (replies : List Hardware.ServiceDma.Reply) (dev : Device) (nonce i : Nat)
    (row : Circulate.Row) (grant : Sys.KServiceRecovery.Job) : Prop where
  cancelled : grant.q.cancel = true →
    ServiceResidentCalls.work row.entry = none ∧ row.report.service = 0 ∧
    Repeat.toll row.sel row.entry + Resume.bill row.entry = 788 ∧
    row.entry.response = .cancelled ∧ grant.after.fuel = grant.a.fuel ∧
    grant.after.epoch = grant.a.epoch + 1
  paid : grant.q.cancel = false →
    Repeat.toll row.sel row.entry = 110 ∧ ServiceResidentCalls.work row.entry = some grant.q ∧
    Execution ram pulses replies dev nonce row grant.q
  retired : ∀ {stop}, Shutdown ram pulses replies nonce row.entry row.report stop →
    let owner := Admission.account Admission.bankLayout stop row.entry.frame.owner
    owner = grant.after ∧ owner.fuel + Sys.KServiceRecovery.price grant.q = grant.a.fuel ∧
    owner.epoch = grant.a.epoch + 1 ∧
    (ServicePilotRestoreRaw.raw stop row.report.target.cpu.m.mem).m.mem 0x11b400 = i ∧
    ∀ j, j < 16 → j ≠ row.entry.frame.owner →
      Admission.account Admission.bankLayout stop j = Admission.account Admission.bankLayout row.input j

theorem terms (auth : Conform.Authorized ram origin header f st data old fresh bs (Bootstrap.log rows legs) i row.entry row grant)
    (jobs : ∀ req, ServiceResidentCalls.work row.entry = some req →
      Execution ram pulses replies (f i) header.nonce row req) :
    Terms ram pulses replies (f i) header.nonce i row grant := by
  constructor
  · intro cancel
    obtain ⟨no,zero,delay,sent,held,inc⟩ := skip auth cancel
    refine ⟨no,zero,?_,sent,held,inc⟩
    rw [fees auth,cancel,delay]
    rfl
  · intro run
    obtain ⟨_,att⟩ := auth.observed.attempt
    have job := (Interrupt.paid att.job grant.q).mpr (auth.ran run).1
    exact ⟨by simp [fees auth,run],job,jobs _ job⟩
  · intro stop stopAt
    obtain ⟨owner,serial,others⟩ := retained auth stopAt
    dsimp only
    rw [owner]
    exact ⟨rfl,grant.debited.1,by rw [grant.debited.2.1,grant.ready.1],serial,others⟩

#print axioms Terms
#print axioms terms

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
