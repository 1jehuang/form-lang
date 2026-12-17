import FormLang.Architecture.ServiceResidentInterruptObservation
import FormLang.Architecture.ServiceResidentInterruptPaid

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
open ServicePilotLiveDecode (Text bytes)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotCallWarm (prime)
open ServicePilotLoadedText (decodeAt ingress)
variable {ram : Bytes} {origin bootCpu : XSt} {plan : ServicePilotProbeBoot.Plan}
  {ie : Bool} {st data : ServicePilotWirePoll.Status} {irq : Mask.Supply} {pulses : List ServiceResidentBus.Pulse}
  {v s t : Enroll.S} {header : Sys.KResident.Header} {batch : Sys.KResident.Batch} {j i : Nat}
  {f : Controller.Inputs} {rows : List Circulate.Row} {last : Circulate.End} {legs : List Roundtrip.Leg}
  {dst : Roundtrip.Result} {row : Circulate.Row} {req : Request}
variable {replies : List Hardware.ServiceDma.Reply}

/-- Global publication position i selects the timer device, even with
repeated owners, skipped entries or a final failed exchange. No reset
or re-selection between the stage, invocation and following reset. -/
structure RowProof (ram : Bytes) (pulses : List ServiceResidentBus.Pulse)
    (replies : List Hardware.ServiceDma.Reply) (dev : Device) (i : Nat)
    (row : Circulate.Row) : Prop where
  serial : row.entry.number = i + 1
  charged : row.report.service = ServiceResident.billed row.entry
  bypass : ServiceResidentCalls.work row.entry = none ↔ row.report.service = 0
  execute : ∀ req, ServiceResidentCalls.work row.entry = some req →
    ∃ out result n u z next o final w,
      Resume.Jump ram dev row.sel row.entry row.report req out result n ∧
      ∃ job : Visit ram dev req row.report.target.cpu out n u z next o final w,
        Observed (rep := row.report) pulses replies job

/-- The analogue of the projected service charge on the original checked
stream. No claim about physical time, asynchronous delivery or C entry. -/
theorem atIndex (base : Fence.Contract ram origin)
    (actual : Relay.execute origin ie st data irq pulses = some (.active v,replies))
    (run : Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst)
    (hit : (Fence.published rows legs)[i]? = some row) :
    RowProof ram pulses replies (f i) i row := by
  obtain ⟨frame,_,_,att⟩ := indexed run hit
  refine ⟨att.number,att.job.limits.1,zero att.job,?_⟩
  intro req work
  obtain ⟨_,_,_,jump⟩ := att.job.jump ((paid att.job req).mp work)
  obtain ⟨_,_,inv⟩ := jump.ran
  obtain ⟨_,_,_,_,job⟩ := visit inv
  have seen : Probes ram pulses replies (bytes (Enroll.machine v)) := base.relay actual
  exact ⟨_,_,_,_,_,_,_,_,_,jump,job,observe jump job frame.service seen⟩

def Contract (ram : Bytes) (origin : XSt) : Prop :=
  ∀ {ie st data irq pulses v replies header batch s j t f rows last legs dst i row},
    Relay.execute origin ie st data irq pulses = some (.active v,replies) →
    Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst →
    (Fence.published rows legs)[i]? = some row → RowProof ram pulses replies (f i) i row

theorem execute (ram : Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      (∀ ie st d irq, Responsive.ResponsiveInput st irq → Responsive.Progress ram x ie st d irq) ∧
      Conform.Checked ram x ∧ Fulfill.Approved ram x ∧ Fence.Contract ram x ∧ Contract ram x := by
  obtain ⟨x,boot,front,progress,checked,approved,frame⟩ := Fence.execute ram cpu plan
  exact ⟨x,boot,front,progress,checked,approved,frame,fun actual run hit => atIndex frame actual run hit⟩

#print axioms atIndex
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
