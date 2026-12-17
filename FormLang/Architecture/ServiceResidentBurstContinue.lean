import FormLang.Architecture.ServiceResidentBurstFactor
import FormLang.Architecture.ServiceResidentBurstClock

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

/-- Resume a mixed burst with the exact RAM left by the prefix. -/
theorem resume (pre : Sound cl a) (path : Line a h) (ps qs : List Action)
    (count : ticks (ps ++ qs) = h.index - a.index) :
    let first := Hardware.ServiceDma.run (requests ps) (bytes a.cpu)
    let more := Hardware.ServiceDma.run (requests qs) first.1
    ∃ l, Line a l ∧ l.index = a.index + ticks ps ∧ Line l h ∧
      run ps a.pc a.cpu = some (l.pc, put first.1 l.cpu, first.2) ∧
      run qs l.pc (put first.1 l.cpu) = some (h.pc, put more.1 h.cpu, more.2) := by
  intro first more
  rw [ticks_append] at count
  have order := path.order
  obtain ⟨l, left, idx, right⟩ := path.split (a.index + ticks ps) (by omega) (by omega)
  exact ⟨l, left, idx, right, live pre left ps (by omega),
    factor (pre.line left) right qs (by omega) first.1⟩

#print axioms resume

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
