import FormLang.Architecture.ServiceResidentExpirationBus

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

theorem channels (cert : Cleanup ram before replies cpu)
    (run : executeAt cpu 0x100629 ie read after = some (u,mem,ans)) :
    ServiceResidentBus.Frame cpu 20521 after u mem ans ∧
    Probes ram (before ++ after) (replies ++ ans) mem := by
  obtain ⟨frame, trace⟩ := Outer.Post.cut cert run
  rw [← ServiceResidentBus.events_append] at trace
  exact ⟨frame, Fence.probe trace.1 trace.2⟩

theorem intact (snap : Snapshot ram before replies cpu after u mem ans) (done : 10254 ≤ ticks after)
    (more : List (Hardware.ServiceDma.Request ServiceResidentDma.reserved)) :
    Cleared (Hardware.ServiceDma.run more mem).1 :=
  Fence.clear_after snap.probes (snap.cleared done) more

#print axioms channels
#print axioms intact

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
