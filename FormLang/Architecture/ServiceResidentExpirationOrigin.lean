import FormLang.Architecture.ServiceResidentInterrupt
import FormLang.Architecture.ServiceResidentOuterClock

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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {irr : Nat → Bool} {stop : XSt}

/-- The extra timer is delivered to this restore record, instruction and
memory. Its retirement replaces the quiet suffix, not the recorded prefix. -/
def AtGate (ram : Bytes) (s : ServicePilotHistory.Setup) (a : Mark)
    (irr : Nat → Bool) (stop : XSt) : Prop :=
  let state := view (load pilot ram) a.restore a.cpu a.pc
  let gate := entry a.cpu state s.gf
  TimerGate.Delivered a.cpu state s.gf irr ∧
    ServicePilotHandler.handle resident gate = some ⟨.retire,true,0⟩ ∧
    ServicePilotExitBridge.Expired resident gate stop

/-- The last point records the original switch inputs and gap lengths,
not merely that a replacement pair of deliveries would have been legal. -/
structure Prior (cl : SafeCall ram s c q next b u z o n) (a : Mark)
    (tick d : Tick) (i j k : Nat) : Prop where
  offset : a.index = i+j+k
  path : ∃ pc y x v, ∃ first : One cl tick i pc y x v, ∃ p t mid r,
    ∃ _both : Two first d j p t mid r a.restore, ∃ ref,
      Live p r a.pc a.cpu k ∧ Live p t a.pc ref k ∧
      Point cl a.restore 1 a.pc ref a.cpu (i+j+k)

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
