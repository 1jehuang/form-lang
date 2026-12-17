import FormLang.Architecture.ServiceResidentExpirationArmed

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
variable {replies : List Hardware.ServiceDma.Reply}

/-- A paid entry executes from the actual staged target of the published
row. The same visit supplies every possible expiration position. -/
def Execution (ram : Bytes) (pulses : List ServiceResidentBus.Pulse)
    (replies : List Hardware.ServiceDma.Reply) (dev : Device)
    (nonce : Nat) (row : Circulate.Row) (req : Request) : Prop :=
  ∃ out result n u z next o final w,
    Resume.Jump ram dev row.sel row.entry row.report req out result n ∧
    ∃ job : Visit ram dev req row.report.target.cpu out n u z next o final w,
      Policy (rep := row.report) pulses replies nonce row.entry job

theorem atIndex (jobs : Interrupt.Contract ram origin)
    (actual : Relay.execute origin ie st data irq pulses = some (.active v,replies))
    (run : Bootstrap.Run ram origin ie st data irq pulses v header batch s j t f rows last legs dst)
    (hit : (Fence.published rows legs)[i]? = some row)
    (work : ServiceResidentCalls.work row.entry = some req) :
    Execution ram pulses replies (f i) header.nonce row req := by
  obtain ⟨_,_,_,att⟩ := Interrupt.indexed run hit
  obtain ⟨_,_,_,_,_,_,_,_,_,jump,job,obs⟩ := (jobs actual run hit).execute req work
  have txt := (att.before.picked att.scan.pick).armed.text
  exact ⟨_,_,_,_,_,_,_,_,_,jump,job,policy att.job jump txt obs⟩

#print axioms Execution
#print axioms atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
