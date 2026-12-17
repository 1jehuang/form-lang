import FormLang.Architecture.ServiceResidentReclaimAround
import FormLang.Architecture.ServiceResidentReclaimSliceCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServiceResidentReset (enter)

/-- Only cuts of the live driver are observed. A proof segment identifies
which word it last wrote; determinism identifies the reached CPU. -/
theorem Reset.intermediate {x y w k v} (a : Reset x y)
    (segment : Slice 5 0 (enter x) 28 w 2835)
    (p : drive k ⟨0x11e713,x⟩ = some v) {i : Nat} (hi : i < 256) :
    v.cpu.m.mem (address i) = if 20+11*i ≤ k then 0 else x.m.mem (address i) := by
  by_cases early : k ≤ 5
  · rw [ite_eq_right (by omega)]
    exact a.before early p i
  by_cases late : 2841 ≤ k
  · rw [ite_eq_left (by omega)]
    exact a.after late p i hi
  obtain ⟨q,z,left,_⟩ := segment.cut (by omega : k-5 ≤ 2835)
  have live := follow a.pre a.object .refl left.steps
  have cut := rest (by omega) a.called p
  cases Option.some.inj (live.drive.symm.trans cut)
  have old : (enter x).m.mem (address i) = x.m.mem (address i) :=
    a.before (Nat.le_refl 5) a.called i
  change z.m.mem (address i) = _
  rw [left.cell hi,old]
  split <;> split <;> first | rfl | omega

#print axioms Reset.intermediate

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
