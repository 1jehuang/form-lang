import FormLang.Machine.RecordChain
import FormLang.Machine.RecordSlots

/-! Stability of the local data used to bound recursion. Only words in
    suspended callers matter, never the locals of the executing body. -/
namespace FormLang.Machine.RecordKeep
open Proc Spine DepthGraph DepthData

variable {i f k} {sz : Sizes} {top : Nat} {m n : RAM} {bp sp : Word} {pc q : Nat}

private theorem priorWalk (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling top)
    (old : Back k sz top m bp sp pc q) (same : Same sp.toNat top m n)
    (hit : marked k .walk pc = true) : word n bp 12 = word m bp 12 := by
  cases old with
  | start => exact False.elim ((Nat.not_lt_of_le (by decide)) (RecordChain.high h hit))
  | trap => exact False.elim ((Nat.not_lt_of_le (by decide)) (RecordChain.high h hit))
  | @call s _ _ bp sp _ ms _ lay own _ =>
    obtain ⟨t,mt,e⟩ := List.any_eq_true.mp hit
    obtain ⟨fall,w⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
    have eq := RecordChain.same h mt ms fall
    subst t
    exact RecordSlots.word_eq h fit sm lay own same (by rw [w]; decide)

/-- The exact suspended ranking records persist if RAM from SP to
    the end of the stack is preserved. This includes the walker's
    link to its parent and the event handler's grandparent test. -/
theorem keep (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling top)
    (old : Back k sz top m bp sp pc q) (facts : Records k m bp pc)
    (same : Same sp.toNat top m n) : Records k n bp pc := by
  induction old with
  | start => exact RecordChain.root h (by decide)
  | trap => exact RecordChain.root h (by decide)
  | @call s q vs bp sp prior ms cs lay own back ih =>
    have bound := sm.small
    have size := lay.2.1
    have hi := lay.2.2
    obtain ⟨prevEq,retEq⟩ := same.saved (bp := bp) sm (by omega) hi
    have parent : Same (bp+8+8).toNat top m n := by
      intro a ha
      simp only [UInt64.toNat_add,UInt64.toNat_ofNat] at ha
      exact same a (by omega)
    refine RecordChain.add h ms cs ?_ ?_
    · have one := facts s q vs bp .first ms cs
      have stable := @RecordSlots.word_eq i f k sz top s.owner prior bp sp m n
      refine ⟨fun w v => ?_,fun e v => ?_,fun e v => ?_⟩
      · obtain ⟨a,b,c⟩ := one.1 w v
        rw [stable (j := 2) h fit sm lay own same (by rw [w]; decide),
          stable (j := 12) h fit sm lay own same (by rw [w]; decide),prevEq,retEq]
        exact ⟨a,b,fun hit => (c hit).trans (priorWalk h fit sm back parent hit).symm⟩
      · rw [stable (j := 2) h fit sm lay own same (by rw [e]; decide),retEq]
        exact one.2.1 e v
      · rw [stable (j := 2) h fit sm lay own same (by rw [e]; decide),prevEq,
          RecordSlots.event h sm own back parent e]
        exact one.2.2 e v
    · rw [prevEq,retEq]
      exact ih (previous facts ms cs) parent

end FormLang.Machine.RecordKeep
