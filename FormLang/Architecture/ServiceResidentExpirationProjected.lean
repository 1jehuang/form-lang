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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {irr : Nat → Bool} {stop : XSt}

/-- Project the recorded prefix and retirement. Both completions are alternatives. -/
theorem failure (path : Prior cl a tick d i j k) (irq : AtGate ram s a irr stop) :
    Expired.Failure cl tick d irr i j k stop := by
  obtain ⟨pc,y,x,v,first,p,t,mid,r,both,ref,live,reference,point⟩ := path.path
  have retired := irq.2.2
  have post := ServiceResidentWipe.terminal Expired.resident_wipe false (bytes stop)
  exact ⟨⟨pc,y,x,v,first,p,t,mid,r,a.restore,both,a.pc,ref,a.cpu,live,reference,point,irq,
    ServicePilotTickComplete.finish first.point, ServicePilotTickComplete.finish both.point⟩,
    point.matched.work, retired.ticks, retired.branch, retired.refused, post, post.status, post.erased⟩

#print axioms failure
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
