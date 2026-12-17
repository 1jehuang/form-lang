import FormLang.Architecture.ServiceResidentReclaimRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- A nonzero read falls through the loop branch directly to the failure exit. -/
theorem refuse {x : XSt} (t : Text x.m.mem) (lt : x.r 9 < 256)
    (hit : Hit x.m (address (x.r 9)) false) (bad : x.m.mem (address (x.r 9)) ≠ 0) :
    Trail 4 ⟨0x11e771,x⟩ ⟨0x11e450,ServiceResidentReset.failure x⟩ := by
  let y := { touch x (address (x.r 9)) with cf := false, zf := false }
  have test : Trail 1 ⟨0x11e771,x⟩ ⟨0x11e77a,y⟩ := by
    have h := fire (x := x) (at_11e771 t) (by decide) ⟨lt,hit⟩
    change Trail 1 _ ⟨0x11e77a,{ touch x (address (x.r 9)) with cf := false, zf := decide (x.m.mem (address (x.r 9)) = 0) }⟩ at h
    rw [decide_eq_false bad] at h
    exact h
  have back := fire (x := y) (at_11e77a t) (by decide) trivial
  have fail := fire (x := y) (at_11e77c t) (by decide) trivial
  have stop := fire (x := y.set 1 (x.r 14 % 2^32)) (at_11e77f t) (by decide) trivial
  have endPC : 0x11e77f + 5 - 0x334 = 0x11e450 := by decide
  change Trail 1 _ ⟨0x11e77f + 5 - 0x334,y.set 1 (x.r 14 % 2^32)⟩ at stop
  rw [endPC] at stop
  exact ((test.join back).join fail).join stop

#print axioms refuse

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
