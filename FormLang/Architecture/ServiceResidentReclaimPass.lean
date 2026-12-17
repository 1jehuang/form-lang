import FormLang.Architecture.ServiceResidentReclaimRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- A zero read takes the back edge, then tests the incremented index. -/
theorem pass {x : XSt} (t : Text x.m.mem) (lt : x.r 9 < 256)
    (hit : Hit x.m (address (x.r 9)) false) (zero : x.m.mem (address (x.r 9)) = 0) :
    Trail 5 ⟨0x11e771,x⟩ ⟨if x.r 9 + 1 = 256 then 0x11ea01 else 0x11e771,
      ServiceResidentReset.advance x⟩ := by
  let y := { touch x (address (x.r 9)) with cf := false, zf := true }
  have test : Trail 1 ⟨0x11e771,x⟩ ⟨0x11e77a,y⟩ := by
    have h := fire (x := x) (at_11e771 t) (by decide) (And.intro lt hit)
    change Trail 1 _ ⟨0x11e77a,{ touch x (address (x.r 9)) with
      cf := false, zf := decide (x.m.mem (address (x.r 9)) = 0) }⟩ at h
    rw [zero] at h
    exact h
  have back : Trail 1 ⟨0x11e77a,y⟩ ⟨0x11e760,y⟩ :=
    fire (x := y) (at_11e77a t) (by decide) trivial
  let z := (act .inc 4 ⟨0x11e760,y⟩).cpu
  have inc : Trail 1 ⟨0x11e760,y⟩ ⟨0x11e764,z⟩ :=
    fire (x := y) (at_11e760 t) (by decide) trivial
  have limit : Trail 1 ⟨0x11e764,z⟩ ⟨0x11e76b,ServiceResidentReset.advance x⟩ :=
    fire (x := z) (at_11e764 t) (by decide) trivial
  have done := fire (x := ServiceResidentReset.advance x) (at_11e76b t) (by decide) trivial
  change Trail 1 _ ⟨if decide (x.r 9 + 1 = 256) then 0x11ea01 else 0x11e771,
    ServiceResidentReset.advance x⟩ at done
  simp only [decide_eq_true_eq] at done
  exact (((test.join back).join inc).join limit).join done

#print axioms pass

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
