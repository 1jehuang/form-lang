import FormLang.Architecture.ServiceResidentBurstLimit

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
variable {cl : SafeCall ram s c q next b u z o n} {a : Mark}

/-- Equal tick counts and ordered requests give the same resident result, including overflow. -/
theorem shuffle (pre : Sound cl a) {ps qs : List Action} (time : ticks ps = ticks qs)
    (tape : requests ps = requests qs) : run ps a.pc a.cpu = run qs a.pc a.cpu := by
  by_cases over : n < a.index + ticks ps
  · rw [(blocked pre ps).mpr over, (blocked pre qs).mpr (time ▸ over)]
  obtain ⟨h, path, idx⟩ := (span pre.1 (ticks ps)).mpr (Nat.le_of_not_lt over)
  rw [live pre path ps (by omega), live pre path qs (by omega), tape]

#print axioms shuffle

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
