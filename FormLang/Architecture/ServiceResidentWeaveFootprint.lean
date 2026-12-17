import FormLang.Architecture.ServiceResidentBurst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotWitnessElf (pilot)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Fence (Outside Alike)
open Burst (put)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {u v : St}
  {x y : XSt} {pc left : Nat} {tick : Tick}

theorem outside (sw : Switch ram s tick u pc x left y v)
    (ready : BootCacheWalk.Ready pilot .a x.m) : Outside x y := by
  intro p hp
  unfold reserved at hp
  by_cases low : p < 0x101000
  · exact Scrub.switch_low sw ready p low
  · exact sw.fresh.controller p (by omega)

/-- Restore the reference exterior in the fixed 64-bit projection. -/
theorem rebase (m : Bytes) (out : Outside (put m x) y) :
    Outside x (put (bytes x) y) ∧ put m (put (bytes x) y) = y := by
  constructor
  · intro p hp
    have same : (put (bytes x) y).m.mem p = (put (bytes x) (put m x)).m.mem p := by
      change Burst.merge (bytes x) y.m.mem p = Burst.merge (bytes x) (put m x).m.mem p
      unfold Burst.merge
      rw [out p hp]
    rwa [Burst.twice, Burst.put_self] at same
  · have same : Alike m (bytes y) := fun p hp =>
      (out.byte p hp).trans (Burst.external m x hp)
    rw [Burst.twice, ← Burst.agree same y, Burst.put_self]

#print axioms outside
#print axioms rebase

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
