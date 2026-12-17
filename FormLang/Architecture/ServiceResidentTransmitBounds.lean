import FormLang.Architecture.ServiceResidentTransmitPrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem overMono (ws : List Field) {m n : Nat} (h : m ≤ n) : over ws m ≤ over ws n := by
  induction ws generalizing m n with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    rw [over, over]
    apply Nat.add_le_add_left
    by_cases hm : m < w.size
    · rw [ite_eq_left hm]
      split
      · exact Nat.mul_le_mul_left _ h
      · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hm)) (Nat.le_add_right _ _)
    · rw [ite_eq_right hm, ite_eq_right (by omega)]
      exact Nat.add_le_add_left (ih (by omega)) _

private theorem partialOver {n : Nat} (h : n < 35) : 1 ≤ over fields n ∧ over fields n ≤ 203 := by
  exact ⟨overMono fields (Nat.zero_le n), overMono fields (show n ≤ 34 by omega)⟩

/-- Instruction bill for the fixed resident projection, conditional on a traffic walk. -/
theorem bound {st i j ok ops v}
    (p : Traffic.Walk st i (Traffic.send (Answer.record v)) j ok ops) :
    (if ok then bill st i j ok ops.length = 8*(j-i)+209 ∧
      489 ≤ bill st i j ok ops.length ∧ bill st i j ok ops.length ≤ 280000209 ∧
      (bill st i j ok ops.length = 489 ↔ j = i+35)
    else 8 ≤ bill st i j ok ops.length ∧ bill st i j ok ops.length ≤ 280000205) := by
  obtain ⟨pref, full, lo, hi⟩ := sent p
  rw [length] at full
  cases ok with
  | true =>
    have eq := full.mp rfl
    simp only [bill, pulse, ↓reduceIte, eq, show over fields 35 = 209 from rfl] at lo hi ⊢
    refine ⟨True.intro, ?_, ?_, ?_⟩ <;> omega
  | false =>
    have size := congrArg List.length pref
    simp only [Traffic.send, List.length_map, List.length_take, length] at size
    simp only [bill, pulse, Bool.false_eq_true, ↓reduceIte] at lo hi ⊢
    have ne : ops.length ≠ 35 := fun e => Bool.false_ne_true (full.mpr e)
    have lt : ops.length < 35 := by omega
    have cost := partialOver lt
    split <;> omega

#print axioms bound

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
