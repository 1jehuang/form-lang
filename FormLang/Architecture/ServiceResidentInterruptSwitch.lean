import FormLang.Architecture.ServiceResidentInterruptTrack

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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h : Mark}

theorem Located.timer (pre : Located cl a) :
    ServicePilotPrefixTimer.Prefix (ServicePilotLoadedRun.load ServicePilotWitnessElf.pilot ram)
      a.restore a.cpu a.pc a.index a.credit := by
  cases pre with
  | first frame full seg =>
    rw [frame, full]
    exact (cl.every seg).timer
  | afterTick point => exact point.timer

theorem Sound.change (pre : Sound cl a) (sw : Change cl a tick h) : Sound cl h := by
  obtain ⟨_, point⟩ := sw.point
  refine ⟨.afterTick point, pre.2.trans ?_⟩
  intro p outside
  unfold reserved at outside
  by_cases low : p < 0x101000
  · exact Scrub.switch_low sw.switched pre.1.timer.ready p low
  · exact sw.switched.fresh.controller p (by omega)

#print axioms Located.timer
#print axioms Sound.change

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
