import FormLang.Architecture.ServiceResidentBurstStep
import FormLang.Architecture.ServiceResidentBurstSpan
import FormLang.Architecture.ServiceResidentBurstPutStep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open Preemption (Device)
open ServicePilotLoadedText (decodeAt)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}

/-- A CPU instruction reads the current, *modified* RAM. Requests likewise
use the actual machine, not a replay oracle. The right side separates the
two effects and is a conclusion, not input to the interpreter. -/
theorem factor (pre : Sound cl a) (path : Line a h) (ps : List Action)
    (count : ticks ps = h.index - a.index) (m : Bytes) :
    let ds := Hardware.ServiceDma.run (requests ps) m
    run ps a.pc (put m a.cpu) = some (h.pc, put ds.1 h.cpu, ds.2) := by
  induction ps generalizing a m with
  | nil =>
    cases stationary path count.symm
    rfl
  | cons cmd ps ih =>
    cases cmd with
    | cpu =>
      rw [ticks] at count
      obtain ⟨e, left, idx, exec, right⟩ := unroll path (by omega)
      rw [run, one m pre.1 exec]
      exact ih (pre.line left) right (by omega) m
    | io r =>
      obtain ⟨store, reply⟩ := applied m a.cpu r
      have tail := ih pre path count (Hardware.ServiceDma.step r m).1
      simp only [run,store,reply,tail]
      rfl

/-- Start from the machine that the actual guest reached, with no
additional update or installation precondition. -/
theorem live (pre : Sound cl a) (path : Line a h) (ps : List Action)
    (count : ticks ps = h.index - a.index) :
    let ds := Hardware.ServiceDma.run (requests ps) (bytes a.cpu)
    run ps a.pc a.cpu = some (h.pc, put ds.1 h.cpu, ds.2) := by
  simpa only [put_self] using factor pre path ps count (bytes a.cpu)

#print axioms factor
#print axioms live

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
