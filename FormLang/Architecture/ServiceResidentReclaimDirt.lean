import FormLang.Architecture.ServiceResidentReclaimDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- In the resident readback projection, each preceding zero costs five
instructions and the first nonzero word takes four to reach the epilogue. -/
theorem dirty {x : XSt} {i : Nat} (hot : ServiceResidentReset.Readable x)
    (idx : x.r 9 = 0) (lt : i < 256) (ok : ∀ j, j < i → x.m.mem (address j) = 0)
    (bad : x.m.mem (address i) ≠ 0) :
    ∃ y, Scan x 0x11e450 y (5*i+4) ∧ y.r 9 = i ∧ y.m.mem = x.m.mem ∧
      y.r 1 = x.r 14 % 2^32 := by
  obtain ⟨pc, y, n, scan⟩ := Scan.total hot (by rw [idx]; decide)
  obtain ⟨fail, _, early, status, mismatch, cost⟩ := scan.failed idx lt bad
  have first : y.r 9 = i := Nat.le_antisymm early (Nat.le_of_not_gt fun h => mismatch (ok _ h))
  refine ⟨y, ?_, first, scan.result.memory, status⟩
  rwa [fail, cost, first] at scan

#print axioms dirty

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
