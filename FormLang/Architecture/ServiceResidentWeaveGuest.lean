import FormLang.Architecture.ServiceResidentWeaveReturn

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

open ServicePilotGuestDecode (leave interrupt)
open Guest.Low.Wrapper (response)
open Sys.KInvoke Sys.KService

theorem Live.guest (l : Live cl a) (eq : a.index = n) :
    interrupt resident a.cpu = some (129,0x200007) ∧
    BootCacheWalk.Ready resident .a (leave a.cpu).m ∧
    (leave a.cpu).r RSP = 0x205000 ∧
    response (leave a.cpu) = (engine q.input q.code).elim .invalid Response.result ∧
    (((leave a.cpu).r 0 = 0 ∧ (leave a.cpu).r 2 = 0) ∨
     ((leave a.cpu).r 0 = 1 ∧ (leave a.cpu).r 2 < 256)) := by
  obtain ⟨_, _, dest, _, regs, _⟩ := l.ret eq
  have run := cl.execution.run
  have ax : (leave a.cpu).r 0 = (leave z).r 0 := regs 0 (by decide)
  have dx : (leave a.cpu).r 2 = (leave z).r 2 := regs 2 (by decide)
  refine ⟨?_, Same.ready (ServicePilotGprRestore.ready_withReg l.safe.ready _), ?_, ?_, ?_⟩
  · have h := run.int
    rw [interrupt, (ServicePilotCode.user ServicePilotRetirement.pilot_checks.code).1, run.target] at h
    rw [interrupt, (ServicePilotCode.user resident_checks.code).1, dest]
    exact h
  · change a.cpu.r RSP + 8 = _
    rw [regs RSP (by decide), run.returned.stack]
  · unfold response
    rw [ax, dx]
    exact run.answer
  · rw [ax, dx]
    exact run.canonical

#print axioms Live.guest
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
