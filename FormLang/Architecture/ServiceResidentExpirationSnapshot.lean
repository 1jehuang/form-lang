import FormLang.Architecture.ServiceResidentExpirationFrontier
import FormLang.Architecture.ServiceResidentExpirationReport
import FormLang.Architecture.ServiceResidentExpirationDevice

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
open ServiceResidentBus (Pulse Sense executeAt ticks faithful)
open ServiceResidentWipe.Scrub (S)
open Hardware.ServiceDma (Reply)
variable {ram mem : Bytes} {cpu : XSt} {before after : List Pulse}
  {ans replies : List Reply} {ie : Bool} {read : Sense} {u : S}

/-- Every defined live cleanup prefix respects the same device history.
This includes an untrusted scan, which need not produce any status. -/
theorem snapshot (cert : Cleanup ram before replies cpu)
    (run : executeAt cpu 0x100629 ie read after = some (u,mem,ans)) :
    Snapshot ram before replies cpu after u mem ans := by
  obtain ⟨frame,obs⟩ := channels cert run
  refine ⟨frame,obs,fun done => (frame.late done).2,?_⟩
  intro sent
  obtain ⟨le,_,readback,last⟩ := frontier cert run sent
  exact ⟨(frame.late le).2,reported readback last sent⟩

#print axioms snapshot

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
