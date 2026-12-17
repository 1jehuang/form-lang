import FormLang.Architecture.ServiceResidentBurstInstruction
import FormLang.Architecture.ServiceResidentBurstFetch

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

/-- Preserve the optional result too: replacing the exterior cannot
turn a pending RET into a further step, or introduce a new fault. -/
theorem step (m : Bytes) (loc : Located cl a) :
    Interrupt.drive 1 a.pc (put m a.cpu) =
      (Interrupt.drive 1 a.pc a.cpu).map (fun r => (r.1,put m r.2)) := by
  obtain ⟨⟨op,len,d,lo,pos,hi⟩,safety⟩ := loc.access
  have exec := execute_op m loc.timer.ready op (safety d)
  simp only [Interrupt.drive,decode m _ lo,d,ite_eq_left (And.intro lo (And.intro pos hi)),
    branch,exec]
  cases Guest.Fetch.byteNext ((a.pc : Int) + len) a.cpu op with
  | none => rfl
  | some pc => cases pc <;> rfl

theorem one (m : Bytes) (loc : Located cl a)
    (exec : Interrupt.drive 1 a.pc a.cpu = some (p,x)) :
    Interrupt.drive 1 a.pc (put m a.cpu) = some (p,put m x) := by
  rw [step m loc,exec]
  rfl

#print axioms step
#print axioms one

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
