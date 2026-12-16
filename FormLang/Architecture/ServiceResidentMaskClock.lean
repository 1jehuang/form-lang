import FormLang.Architecture.ServiceResidentMaskOutcome
import FormLang.Architecture.ServiceResidentMaskWake
import FormLang.Architecture.ServiceResidentMaskCausal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {f : Supply} {s t : S} {i j n : Nat}

private theorem pastExit (run : follow st d f i s = some t) (done : exit t.pc)
    (lt : i < j) : follow st d f j s = none := by
  have stop : advance st d f t = none := by
    have ne : t.pc ≠ 0x1005f9 := by unfold exit at done; omega
    rw [advance, ite_eq_right ne, step, ite_eq_left (show stopped t.pc from Or.inr done)]
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le lt
  rw [eq, Nat.succ_add, ← Nat.add_succ, follow_add, run, Option.bind_some, follow, stop]
  rfl

/-- Exact mixed instruction/IRQ fuel and replay up to every cut of a completed path. -/
theorem Path.clock (p : Path st d f n s t) (done : exit t.pc) : Clock st d f s n t := by
  have cost (k : Nat) : follow st d f k s ≠ none ↔ k ≤ n := by
    constructor
    · exact fun h => Nat.le_of_not_gt fun lt => h (pastExit p.run done lt)
    · intro le
      obtain ⟨_, a, _⟩ := p.cut k le
      rw [a.run]
      exact nofun
  have early {k v} (run : follow st d f k s = some v) (lt : k < n) : ¬exit v.pc :=
    fun h => (cost n).mpr (Nat.le_refl _) (pastExit run h lt)
  refine ⟨p, done, ?_, cost, ?_⟩
  · intro k
    constructor
    · rintro ⟨v, run, h⟩
      exact Nat.le_antisymm ((cost k).mp (by rw [run]; exact nofun))
        (Nat.le_of_not_gt fun lt => early run lt h)
    · rintro rfl
      exact ⟨t, p.run, done⟩
  · intro k le
    obtain ⟨v, a, b⟩ := p.cut k le
    obtain ⟨reads, rx, sent, replay⟩ := a.effect
    obtain ⟨reads', rx', _⟩ := b.effect
    exact ⟨v, a.run, a, b, early a.run, a.keep, reads, reads', rx, rx', sent,
      fun alt data g x y z => (replay alt data g x y z).run⟩

#print axioms Path.clock

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
