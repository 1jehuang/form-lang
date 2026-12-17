import FormLang.Architecture.ServiceResidentReclaimPass
import FormLang.Architecture.ServiceResidentReclaimRefuse
import FormLang.Architecture.ServiceResidentReclaimDirt
import FormLang.Architecture.ServiceResidentReclaimCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
/-- Refine a scan in either direction of the comparison to fetched
instructions on the actual machine. In particular the register i is
incremented only *after* a passing comparison. -/
theorem scan {x : XSt} {pc y n} (a : Scan x pc y n) (t : Text x.m.mem) :
    Trail n ⟨0x11e771,x⟩ ⟨pc,y⟩ := by
  induction a with
  | mismatch lt hit bad => exact refuse t lt hit bad
  | last hit z done =>
    have p := pass t (by omega) hit z
    rwa [ite_eq_left done] at p
  | more hit z lt _ ih =>
    have p := pass t (by omega) hit z
    rw [ite_eq_right (by omega)] at p
    rw [Nat.add_comm]
    exact p.join (ih t)

/-- No assumption of clean RAM at the readback boundary. The loop may
reach the answer test exactly when all 256 cells are zero. -/
theorem readback {x : XSt} (t : Text x.m.mem) (hot : ServiceResidentReset.Readable x)
    (idx : x.r 9 = 0) :
    ∃ pc y n, Trail n ⟨0x11e771,x⟩ ⟨pc,y⟩ ∧ ServiceResidentReset.Scanned x pc y n ∧
      (pc = 0x11ea01 ↔ Clean x) ∧ n ≤ 1280 := by
  obtain ⟨pc,y,n,s⟩ := Scan.total hot (by omega)
  refine ⟨pc,y,n,scan s t,s.result,s.continue_iff idx,?_⟩
  rcases s.result.stop with ⟨_,_,_,_,cost⟩ | ⟨_,lt,_,_,_,cost⟩ <;> omega

#print axioms scan
#print axioms readback

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
