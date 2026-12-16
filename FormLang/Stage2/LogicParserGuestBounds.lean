import FormLang.Stage2.LogicParserGuest

/-! The publication proof needs bounds even on *unused* words. Numeric
arguments use the five-digit lexical limit. The one-based indices, which
are not source numerals, are bounded instead by the command count. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes Token Tokens Command Steps encode pack)
open LogicCheck (Tactic)

private def SmallToken : Token → Prop
  | .number n => n < 100000
  | _ => True

private theorem command_bounds {names cmd t next} (proof : Command names cmd t next)
    (values : ∀ x ∈ cmd, SmallToken x) (count : names.length < 8192) :
    next.length ≤ names.length + 1 ∧ ∀ x ∈ encode t, x < 100000 := by
  cases proof with
  | atIndex earlier =>
    have := List.idxOf_lt_length_of_mem earlier
    simp [SmallToken,encode] at values ⊢; omega
  | _ => simp [SmallToken,encode] at values ⊢ <;> omega

private theorem step_bounds {names ts steps} (proof : Steps names ts steps)
    (values : ∀ x ∈ ts, SmallToken x) (count : names.length + steps.length ≤ 8192) :
    ∀ x ∈ pack steps, x < 100000 := by
  induction proof with
  | last cmd =>
    simp only [List.length_singleton] at count
    simpa [pack] using (command_bounds cmd values (by omega)).2
  | more cmd _ ih =>
    rw [List.length_cons] at count
    obtain ⟨head,tail⟩ := List.forall_mem_append.mp values
    obtain ⟨growth,small⟩ := command_bounds cmd head (by omega)
    exact List.forall_mem_append.mpr ⟨small,ih (List.forall_mem_cons.mp tail).2 (by omega)⟩

namespace Scripted
variable {s r t : St} {goal script : Bytes} {a : Names} {gs : List Raw} {ts : Tokens}
  {ind : Option Nat} {steps : List Tactic}
  (h : Scripted s r t goal script a gs ts ind steps)
include h

theorem lo : 0 < steps.length := h.prepared.proof.nonempty

theorem hi : steps.length ≤ 8192 := h.prepared.mem.bound

theorem argument_bound : ∀ x ∈ pack steps, x < 100000 := by
  have values : ∀ x ∈ ts, SmallToken x := by
    intro x mem
    cases x with
    | number n => exact ((LogicSource.lex_iff.mp h.script_lex).number mem).1
    | _ => exact trivial
  have count := h.hi
  cases h.prepared.proof with
  | direct proof => exact step_bounds proof values (by simpa using count)
  | induction proof =>
    exact step_bounds proof (fun _ hit => values _ (.tail _ (.tail _ (.tail _ hit)))) (by simpa using count)

theorem small : ∀ x ∈ pack steps, x < 2^64 := fun x hit =>
  Nat.lt_trans (h.argument_bound x hit) (by decide)

end Scripted
end FormLang.Stage2.LogicParserGuest
