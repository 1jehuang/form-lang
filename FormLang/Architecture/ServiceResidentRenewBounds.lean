import FormLang.Architecture.ServiceResidentRenewDecision

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KResident (done)
/-- Fixed 64-bit resident projection for the accepted zero mask through RET. -/
private theorem elapsed {count : Nat} {st : Status} {i lo hi j : Nat} {ok : Bool} {ops : List Traffic.Op}
    (a : i < lo) (b : lo < hi) (cap : hi-lo ≤ 1000000)
    (p : Traffic.Walk st hi (Traffic.send (done count)) j ok ops) :
    let n := Mask.acceptedCost (lo-i) (hi-lo) + Done.bill st hi j ok ops.length
    n ≤ 8*(j-i)+112 ∧
    (ok = true → 217 ≤ n) := by
  obtain ⟨floor, _, ceiling, _⟩ := Mask.charge (Nat.sub_pos_of_lt a) (Nat.sub_pos_of_lt b) cap
  obtain ⟨success, failure⟩ := Done.bound p
  dsimp only
  constructor
  · have progress : hi ≤ j := by
      obtain ⟨_, _, _, walk, lower, _⟩ :=
        ServiceResident.Abort.finite st hi (Traffic.send (done count)) (Traffic.send_fixed _)
      obtain ⟨rfl, rfl, rfl⟩ := walk.unique p
      omega
    have size : ops.length ≤ 12 := by
      cases ok with
      | false => exact Nat.le_of_lt (failure rfl).1
      | true =>
        rw [(success rfl).1, Traffic.send, List.length_map, done, List.length_append,
          show "DONE".toUTF8.toList.length = 4 by decide +kernel]
        exact Nat.le_refl 12
    have upper : Done.bill st hi j ok ops.length ≤ 8*(j-hi)+85 := by
      unfold Done.bill
      repeat' split
      all_goals omega
    omega
  · intro h
    obtain ⟨_, lower, _⟩ := success h
    omega

/-- Finite decisions in the fixed 64-bit projection are charged to actual polls. -/
theorem Decision.bound {x count st d f s n t} (p : Decision x count st d f s n t) :
    n ≤ 8*(t.reads-s.reads)+112 ∧ (t.pc = 0x1003da → t.ax = 1 → 217 ≤ n) ∧
    (t.pc = 0x11e4c0 → 36 ≤ n) := by
  cases p with
  | refused _ upper r =>
    refine ⟨by omega, ?_, ?_⟩
    · simp [r.result]
    · simp [r.pc]
  | search c _ pc =>
    have low := c.low
    have high := c.high
    obtain ⟨floor, _, upper, _⟩ := Mask.charge (Nat.sub_pos_of_lt low)
      (Nat.sub_pos_of_lt high) c.cap
    exact ⟨by omega, by simp [pc], fun _ => floor⟩
  | @stop lo v j ok ops t c w r _ =>
    obtain ⟨upper, success⟩ := elapsed c.low c.high c.cap w
    refine ⟨by rw [r.cursor]; exact upper, ?_, by simp [r.pc]⟩
    cases ok with
    | false => simp [r.result]
    | true => exact fun _ _ => success rfl

#print axioms Decision.bound

theorem Decision.billed {x count st d f s n t} (p : Decision x count st d f s n t) :
    n + Done.extra t ≤ 8*(t.reads-s.reads)+20636 := by
  have upper := p.bound.1
  have cleanup : Done.extra t ≤ 20524 := by
    unfold Done.extra
    split
    · cases decide (t.ax = 1) <;> decide
    · decide
  omega

#print axioms Decision.billed

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
