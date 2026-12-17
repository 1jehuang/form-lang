import FormLang.Architecture.ServiceResidentInterruptSwitch
import FormLang.Architecture.ServiceResidentInterruptSafety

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

theorem Located.cache (a0 : Located cl a) : Inactive a.cpu ∧
    (∀ tag, tag ≠ 0 → a.cpu.m.tlb tag = fun _ => none) ∧ a.cpu.m.pkru = 0 := by
  cases a0 with
  | first _ _ seg =>
    refine ⟨ServicePilotTickPoint.before cl seg, ?_, (ServicePilotTickContext.context cl seg).2.1⟩
    -- Any existing translation would survive the remaining steps to RET.
    have loaded := cl.decoded.run.trace_iff.mp seg
    obtain ⟨_, _, _, _, _, _, rest⟩ := ServicePilotGuestDecode.every_prefix
      ServicePilotInvokeBytes.pilot_check cl.execution.run ((ServicePilotLoadedText.trace_iff ram).mp loaded)
    intro tag ne
    funext v
    exact ServicePilotTextFetch.tlb_none_before rest
      (congrFun (ServicePilotActiveOnly.ret_tlb cl.execution tag ne) v)
  | afterTick point =>
    have sync := point.matched.sync
    refine ⟨point.inactive, ?_, sync.key⟩
    intro tag ne
    exact sync.inactive tag (point.inactive tag ne).1

#print axioms Located.cache
end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
