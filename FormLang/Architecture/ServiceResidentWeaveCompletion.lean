import FormLang.Architecture.ServiceResidentWeaveGuest
import FormLang.Architecture.ServiceResidentWeaveControl
import FormLang.Architecture.ServiceResidentWeaveContext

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
open ServicePilotRetirement (Endpoint Completed)

/-- Compare against the original suspended frame with the *current* exterior
bytes. This is only the left index of Endpoint: the machine taking the
interrupt and the restore it uses below are both from the mixed path. -/
theorem Live.endpoint (l : Live cl a) (eq : a.index = n) :
    Endpoint resident q (put (bytes a.cpu) (entryState s c q u)) a.cpu := by
  obtain ⟨int, ready, stack, ans, canonical⟩ := l.guest eq
  have irq := l.irq
  have ctx := context cl (bytes a.cpu)
  have root : a.cpu.m.cr3 = (put (bytes a.cpu) (entryState s c q u)).m.cr3 :=
    irq.job.trans cl.execution.start.job.symm
  exact ⟨int,ready,stack,root,irq.root.trans (root.trans ctx.root.symm),
    irq.peer.trans ctx.peer.symm,l.controller eq,ans,canonical⟩

/-- Deliver on the actual memory, not on a reinstalled copy of the call. -/
theorem Live.finish (l : Live cl a) (eq : a.index = n) :
    ∃ y, Completed resident q (put (bytes a.cpu) (entryState s c q u))
      a.cpu a.restore (bytes a.cpu) s.gf y :=
  ServicePilotRetirement.at_endpoint resident_checks (context cl _) (l.endpoint eq)
    l.cs (bytes a.cpu) s.gf

#print axioms Live.endpoint
#print axioms Live.finish

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
