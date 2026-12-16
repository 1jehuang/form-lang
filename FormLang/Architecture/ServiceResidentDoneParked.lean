import FormLang.Architecture.ServiceResidentDoneClock
import FormLang.Architecture.ServiceResidentMaskContract

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {f : Mask.Supply} {s t : S} {n : Nat}

private theorem quietCut (p : ∃ v, Mask.Path st d f n s v ∧ v.rx = s.rx ∧ ¬ Mask.exit v.pc) :
    ∃ v, Flow st d f n s v ∧ v.rx = s.rx ∧ ¬ endPC v.pc := by
  obtain ⟨v, path, rx, off⟩ := p
  exact ⟨v, .cpu path, rx, fun h => off (h.imp_right Or.inr)⟩

/-- Without a wake the parked cut is the last defined fuel of the combined projection. -/
theorem parked (p : Mask.Stuck st d f s n t) :
    (∀ k, drive st d f k s ≠ none ↔ k ≤ n) ∧
    ∀ k ≤ n, ∃ v, Flow st d f k s v ∧ v.rx = s.rx ∧ ¬ endPC v.pc := by
  refine ⟨fun k => ⟨?_, ?_⟩, fun k le => quietCut (p.cuts k le)⟩
  · intro run
    apply Nat.le_of_not_gt
    intro lt
    have off : ¬ Site t.pc := by rw [p.park.pc]; decide
    have stop : tick st d f t = none := by
      rw [tick, ite_eq_right off, Mask.blocked p.park p.absent]
    obtain ⟨j, eq⟩ := Nat.exists_eq_add_of_le lt
    apply run
    rw [eq, Nat.succ_add, ← Nat.add_succ, drive_add, prior p.path, Option.bind_some, drive, stop]
    rfl
  · intro le
    obtain ⟨_, path, _⟩ := p.cuts k le
    rw [prior path]
    exact nofun

theorem quiet_forever (p : Mask.Forever st d f s) :
    ∀ k, ∃ v, Flow st d f k s v ∧ v.rx = s.rx ∧ ¬ endPC v.pc :=
  fun k => quietCut (p.every k)

#print axioms parked
#print axioms quiet_forever

end FormLang.Architecture.ServiceResidentWitnessElf.Done
