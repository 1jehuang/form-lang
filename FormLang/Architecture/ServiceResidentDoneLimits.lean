import FormLang.Architecture.ServiceResidentDoneOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Finite decisions in the fixed 64-bit projection are charged to actual polls. -/
theorem Decision.bound {ram x h st d f s n t} (p : Decision ram x h st d f s n t) :
    n ≤ 8*(t.reads-s.reads)+112 ∧ (t.pc = 0x1003da → t.ax = 1 → 217 ≤ n) ∧
    (t.pc = 0x11e4c0 → 36 ≤ n) := by
  cases p with
  | refused _ upper r =>
    refine ⟨by omega, ?_, ?_⟩
    · simp [r.result]
    · simp [r.pc]
  | search c _ pc _ =>
    have low := c.low
    have high := c.high
    obtain ⟨floor, _, upper, _⟩ := Mask.charge (Nat.sub_pos_of_lt low)
      (Nat.sub_pos_of_lt high) c.cap
    exact ⟨by omega, by simp [pc], fun _ => floor⟩
  | @stop lo v j ok ops t c w r _ =>
    obtain ⟨upper, success, _⟩ := elapsed c.low c.high c.cap w
    refine ⟨by rw [r.cursor]; exact upper, ?_, by simp [r.pc]⟩
    cases ok with
    | false => simp [r.result]
    | true => exact fun _ _ => (success rfl).1

#print axioms Decision.bound

end FormLang.Architecture.ServiceResidentWitnessElf.Done
