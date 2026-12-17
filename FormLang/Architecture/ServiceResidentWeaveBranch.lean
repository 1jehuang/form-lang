import FormLang.Architecture.ServiceResidentWeaveGate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}

/-- Classify the projected resident IRQ observation before either branch runs. -/
theorem Live.handler (l : Live cl a) (t : Tick) :
    let state := view (load pilot ram) a.restore a.cpu a.pc
    let observed := ServicePilotHandler.handle resident (entry a.cpu state s.gf)
    TimerGate.Delivered a.cpu state s.gf t.irr ∧
    (observed = some ⟨.retire,true,0⟩ ↔ a.credit = 1) ∧
    (observed = some ⟨.dispatch,true,a.credit-1⟩ ↔ 1 < a.credit) := by
  refine ⟨TimerGate.deliver_prefix l.irq _ _ t.raised, ?_⟩
  obtain ⟨three, two, one⟩ := TimerGate.outcomes l.irq s.gf t.irr t.raised
  have positive := l.pos
  have bound := l.cap
  have cases : a.credit = 1 ∨ a.credit = 2 ∨ a.credit = 3 := by omega
  rcases cases with h | h | h
  · simp [one h, h]
  · simp [two h, h]
  · simp [three h, h]

theorem Live.expires_iff (l : Live cl a) (t : Tick) : Expires ram s a t ↔ a.credit = 1 := by
  refine ⟨?_, fun one => (l.expires one t).1⟩
  rintro ⟨_, refused⟩
  have result := l.handler t
  exact result.2.1.mp (result.1.handle.trans (refused.delivered.handle.symm.trans refused.handler))

#print axioms Live.handler
#print axioms Live.expires_iff
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
