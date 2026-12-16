import FormLang.Architecture.ServiceResidentDeclineAbort
import FormLang.Architecture.ServiceResidentSubmitLoaded

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- Both windows stop at the same step of the fixed 64-bit resident projection. -/
private theorem sameStop {st d s k u j t} (a : Window st d k s u) (b : Window st d j s t) :
    k = j ∧ u = t := by
  have eq := (b.first k).mp ⟨u, a.path.run, a.endAt⟩
  subst j
  exact ⟨rfl, Option.some.inj (a.path.run.symm.trans b.path.run)⟩

theorem Rejected.unique {ram x h st d s k u v k1 u1 v1}
    (a : Rejected ram x h st d s k u v) (b : Rejected ram x h st d s k1 u1 v1) :
    k = k1 ∧ u = u1 ∧ v = v1 := by
  obtain ⟨eq, rfl⟩ := sameStop a.path b.path
  exact ⟨eq, rfl, Option.some.inj (a.ret.run.symm.trans b.ret.run)⟩

theorem Rejected.excludes {ram x h st d s k u v b j y t}
    (a : Rejected ram x h st d s k u v) (ok : Loaded ram x h b st d s j y t) : False := by
  have pc := a.pc.symm.trans ((congrArg S.pc (sameStop a.path ok.path).2).trans ok.entry.2.1)
  exact (by decide : (0x11e450 : Nat) ≠ 0x11ec40) pc

#print axioms Rejected.unique
#print axioms Rejected.excludes

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
