import FormLang.Architecture.ServiceResidentIssueExecution
import FormLang.Architecture.ServiceResidentIssueExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

/-- Every post-parser instruction cut splits the projected admission path exactly. -/
theorem Execution.suffix {x e y w z} (a : Execution x e y w) (g : Gate.Accepted z x e.frame.owner)
    (k : Nat) (v : S) : drive (17 + Packet.charge e.frame + k) (Gate.entry z) = some v ↔
    k ≤ ticks x e ∧ Trail e.frame.owner k (beginAt y e) v ∧
    Trail e.frame.owner (ticks x e - k) v ⟨target (choice x e),w⟩ := by
  constructor
  · intro p
    have bound := (first (a.run g) (terminal (choice x e))
      (17 + Packet.charge e.frame + k)).1.mp (by rw [p]; exact nofun)
    have le : k ≤ ticks x e := Nat.le_of_add_le_add_left bound
    obtain ⟨u, left, right⟩ := a.path.cut le
    rw [drive_add, chain a.parsed g] at p
    cases Option.some.inj (left.drive.symm.trans p)
    exact ⟨le, left, right⟩
  · rintro ⟨_, left, _⟩
    rw [drive_add, chain a.parsed g]
    exact left.drive

/-- Outside the permitted writes, even intermediate stores preserve the original byte. -/
theorem Execution.keep {x e y w z} (a : Execution x e y w) (g : Gate.Accepted z x e.frame.owner)
    {k v} (p : drive (17 + Packet.charge e.frame + k) (Gate.entry z) = some v)
    (b) (away : Away e.frame.owner b) : v.cpu.m.mem b = x.m.mem b := by
  have left := ((a.suffix g k v).mp p).2.1
  exact (left.keep b away).trans (congrFun a.parsed.result.path.frame.mem b)

#print axioms Execution.suffix
#print axioms Execution.keep

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
