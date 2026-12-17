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
open BootPair (token)
open ServicePilotReset (suspended)

theorem context (cl : SafeCall ram s c q next b u z o n) (m : Bytes) :
    ServicePilotRetirement.Context (put m (entryState s c q u)) := by
  suffices ∀ x, ServicePilotRetirement.Context x → ServicePilotRetirement.Context (put m x) from
    this _ cl.execution.start.context
  intro x ctx
  have sp : suspended (put m x) = suspended x :=
    Burst.inside m x.m.mem (a := 0x117010) (by unfold reserved; decide)
  refine ⟨(Burst.inside m x.m.mem (a := token false + 8) (by unfold reserved; decide)).trans ctx.root,
    (Burst.inside m x.m.mem (a := token false + 16) (by unfold reserved; decide)).trans ctx.peer,
    (Burst.inside m x.m.mem (a := 0x117000) (by unfold reserved; decide)).trans ctx.vector, ?_, ?_, ?_⟩
  · rw [sp]; exact ctx.room
  · rw [sp]; exact ctx.limit
  · rw [sp]; exact ctx.align

theorem Live.cs (l : Live cl a) : a.restore.cs = 0x23 := by
  obtain ⟨h,m,pre,rfl⟩ := l.witness
  change h.restore.cs = 0x23
  cases pre.1 with
  | first frame _ _ => rw [frame]; exact cl.execution.start.initial.cs
  | afterTick pt => exact pt.cs

#print axioms context
#print axioms Live.cs

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
