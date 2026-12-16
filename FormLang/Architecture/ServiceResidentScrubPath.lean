import FormLang.Architecture.ServiceResidentCuts
import FormLang.Architecture.ServiceResidentScrubTrace
import FormLang.Architecture.ServiceResidentScrubSwitch

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickPrefix (One Two)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v2 : St}
  {c next z o y x t w z2 : XSt} {b m i pc j p : Nat} {tick d : ServicePilotTickSwitch.Tick}

theorem once_low (cl : SafeCall ram s c q next b u z o m)
    (first : One cl tick i pc y x v) (a : Nat) (ha : a < 0x101000) :
    x.m.mem a = (entryState s c q u).m.mem a := by
  have ready := (cl.every first.ref).timer.ready
  exact (switch_low first.switched ready a ha).trans (reference_low cl first.ref a ha)

theorem twice_low (cl : SafeCall ram s c q next b u z o m)
    (first : One cl tick i pc y x v) (both : Two first d j p t w z2 v2)
    (a : Nat) (ha : a < 0x101000) : z2.m.mem a = (entryState s c q u).m.mem a := by
  have sync := first.point.matched.sync
  obtain ⟨_, _, cut⟩ := ServicePilotTickReplay.every cl first.ref sync both.path
  exact (switch_low both.switched cut.sync.ready a ha).trans
    ((replay_low cl first.ref sync both.path a ha).trans (once_low cl first a ha))

/-- Follow the actual resumed suffix, including an empty gap between switches. -/
theorem path_low (cl : SafeCall ram s c q next b u z o m) {r : ServicePilotTickRound.Pattern m}
    (p : ServiceResidentWitnessElf.Preemption.Path cl r v w) (a : Nat) (ha : a < 0x101000) :
    w.m.mem a = (entryState s c q u).m.mem a := by
  cases r with
  | quiet =>
    obtain ⟨_, rfl⟩ := p
    exact reference_low cl cl.decoded.run.invoke a ha
  | once =>
    obtain ⟨_, _, _, first, suffix, _⟩ := p
    exact (replay_low cl first.ref first.point.matched.sync suffix a ha).trans
      (once_low cl first a ha)
  | twice =>
    obtain ⟨_, _, _, _, first, _, _, _, _, both, suffix, _⟩ := p
    have cut := both.point.matched
    exact (replay_low cl cut.reference cut.sync suffix a ha).trans
      (twice_low cl first both a ha)

#print axioms once_low
#print axioms twice_low
#print axioms path_low
end FormLang.Architecture.ServiceResidentWipe.Scrub
