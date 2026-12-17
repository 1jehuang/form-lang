import FormLang.Architecture.ServiceResidentEchoPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem matched {w st d i r j n v}
    (a : Part w st d i r j true (w.want v) n) :
    Charge w.reader st i (w.want v) j true (w.want v) n := by
  have e := a.range.1
  rw [a.range.2.1.mp rfl, List.take_length] at e
  unfold Part at a
  rwa [← e] at a

private theorem bounds {i j n late : Nat} (lo : i+17 ≤ j) (hi : j ≤ i+17000000)
    (cap : late ≤ 9) (extra : late ≤ j-i-17) (price : n = 8*(j-i)+148+3*late) :
    284 ≤ n ∧ n ≤ 136000175 ∧ (n = 284 ↔ j = i+17) := by
  omega

/-- Instruction count in the resident projection. Only called readers pay a late surcharge. -/
theorem Plan.time {st d v i r j l n} (p : Plan st d v fields i r j l true n) :
    l = r+17 ∧ i+17 ≤ j ∧ j ≤ i+17000000 ∧
    (∃ late, late ≤ 9 ∧ late ≤ j-i-17 ∧ n = 8*(j-i)+148+3*late) ∧
    284 ≤ n ∧ n ≤ 136000175 ∧ (n = 284 ↔ j = i+17) := by
  unfold fields at p
  cases p with | move a t =>
  cases t with | move b t =>
  cases t with | move c t =>
  cases t
  have ra := a.range.2.2
  have rb := b.range.2.2
  have rc := c.range.2.2
  have u := (matched a).success
  have v₁ := (matched b).success
  have v₂ := (matched c).success
  simp [Field.length, Field.reader, Field.size] at ra rb rc u v₁ v₂
  obtain ⟨x, hx⟩ := v₁
  obtain ⟨y, hy⟩ := v₂
  simp only [Field.cost, Field.setup, Field.back, Field.tests, Field.size, ↓reduceIte,
    reduceCtorEq]
  refine ⟨True.intro, ?_, ?_, ⟨x+y, ?_, ?_, ?_⟩, bounds (late := x+y) ?_ ?_ ?_ ?_ ?_⟩
  all_goals omega

#print axioms Plan.time
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
