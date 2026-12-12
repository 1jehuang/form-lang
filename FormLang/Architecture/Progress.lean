import FormLang.Architecture.Concurrent

/-! Recover a component execution from compiled, interleaved action boundaries. -/
namespace FormLang.Architecture.Concurrent.Observer
open Isa Sys

variable {I S A V B : Type} {P : System I S A} (O : Observer P V B)

/-- Recurrence of visible dispatch, not merely of global dispatch. -/
def VisibleOften (event : Nat → I × A) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ ∃ b, O.label (event m) = some b

/-- Local progress need only hold on initialized executions of the observer spec. -/
def LocalProgress (pre post : V → Prop) : Prop :=
  ∀ y : Trace V, O.spec.init (y 0) →
    (∀ k, ∃ b c, O.spec.enabled (y k) b ∧ O.spec.next (y k) b (y (k+1)) c) →
    leadsTo y pre post

private theorem firstVisible {event : Nat → I × A} (fair : O.VisibleOften event) (n : Nat) :
    ∃ m, n ≤ m ∧ (∀ j, n ≤ j → j < m → O.label (event j) = none) ∧
      ∃ b, O.label (event m) = some b := by
  obtain ⟨m, le, hit⟩ := fair n
  have bound : ∃ j, n ≤ j ∧ j ≤ m ∧ ∃ b, O.label (event j) = some b :=
    ⟨m, le, Nat.le_refl _, hit⟩
  clear hit
  induction le with
  | refl =>
    obtain ⟨j, lo, hi, hj⟩ := bound
    exact ⟨j, lo, by intros; omega, hj⟩
  | @step m le ih =>
    by_cases earlier : ∃ j, n ≤ j ∧ j ≤ m ∧ ∃ b, O.label (event j) = some b
    · exact ih earlier
    obtain ⟨k, lo, hi, hk⟩ := bound
    refine ⟨k, lo, ?_, hk⟩
    intro j lower upper
    cases eq : O.label (event j) with
    | none => rfl
    | some b => exact False.elim (earlier ⟨j, lower, by omega, b, eq⟩)

/-- Compress hidden intervals, then lift local responses back to global time.
The visible step uses its actual call cost, not the cost of the whole interval. -/
theorem progress {pre post : V → Prop} (localLaw : O.LocalProgress pre post)
    (compat : Compatible P) (x : Trace MSt) (event : Nat → I × A) (cost : Nat → Cost Res)
    (start : Init P (x 0)) (enabled : ∀ n, Enabled P (x n) (event n))
    (runs : ∀ n, Step P (x n) (event n) (x (n+1)) (cost n))
    (fair : O.VisibleOften event) : leadsTo (O.view ∘ x) pre post := by
  have sim := O.trace compat x event cost start enabled runs
  let fire n := Classical.choose (O.firstVisible fair n)
  have first := fun n => Classical.choose_spec (O.firstVisible fair n)
  let atTime : Nat → Nat := Nat.rec 0 (fun _ t => fire t + 1)
  let y := O.view ∘ x ∘ atTime
  have hidden (k j : Nat) (lo : atTime k ≤ j) (hi : j ≤ fire (atTime k)) :
      O.view (x j) = y k := by
    induction lo with
    | refl => rfl
    | @step i le ih =>
      have h := (sim i).2.2
      rw [(first (atTime k)).2.1 i le hi] at h
      exact Eq.trans h (ih (Nat.le_of_succ_le hi))
  have step (k : Nat) : ∃ b c, O.spec.enabled (y k) b ∧ O.spec.next (y k) b (y (k+1)) c := by
    let m := fire (atTime k)
    obtain ⟨le, _, b, hb⟩ := first (atTime k)
    have h := (sim m).2.2
    change O.label (event m) = some b at hb
    simp only [hb, hidden k m le (Nat.le_refl _)] at h
    exact ⟨b, cost m, h⟩
  have law := localLaw y (O.initial _ start) step
  have cover (n : Nat) : ∃ k, atTime k ≤ n ∧ n ≤ fire (atTime k) := by
    induction n with
    | zero => exact ⟨0, Nat.le_refl _, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨k, lo, hi⟩ := ih
      by_cases h : n = fire (atTime k)
      · rw [h]; exact ⟨k+1, Nat.le_refl _, (first (atTime (k+1))).1⟩
      · exact ⟨k, Nat.le.step lo, by omega⟩
  intro n hn
  obtain ⟨k, lo, hi⟩ := cover n
  have eq := hidden k n lo hi
  obtain ⟨j, le, goal⟩ := law k (eq ▸ (show pre (O.view (x n)) from hn))
  cases Nat.eq_or_lt_of_le le with
  | inl h => subst j; exact ⟨n, Nat.le_refl _, by change post (O.view (x n)); rw [eq]; exact goal⟩
  | inr h =>
    refine ⟨atTime j, ?_, goal⟩
    clear goal le
    induction h with
    | refl => exact Nat.le.step hi
    | @step i _ ih => exact Nat.le_trans ih (Nat.le.step (first (atTime i)).1)

end FormLang.Architecture.Concurrent.Observer

namespace FormLang.Architecture.Concurrent
open Isa Sys
variable {I S A : Type} (P : System I S A) [DecidableEq I] (i : I)

/-- A private component is its own observer. For shared state use a coarser
observer instead of pretending the entire component view stutters. -/
def privateView (frame : ∀ s t, (P i).rely s t → t = s) : Observer P S A where
  spec := (P i).spec
  view := (P i).view
  label e := if i = e.1 then some e.2 else none
  initial _ h := h i
  simulate s e t c _ he hn := by
    by_cases eq : i = e.1
    · subst i; simp only [↓reduceIte]; exact ⟨he, hn.1⟩
    · simp only [eq, ↓reduceIte]; exact frame _ _ (hn.2 i eq)

theorem component_progress (frame : ∀ s t, (P i).rely s t → t = s)
    {pre post : S → Prop} (law : (privateView P i frame).LocalProgress pre post)
    (compat : Compatible P) (x : Trace MSt) (event : Nat → I × A) (cost : Nat → Cost Res)
    (start : Init P (x 0)) (enabled : ∀ n, Enabled P (x n) (event n))
    (runs : ∀ n, Step P (x n) (event n) (x (n+1)) (cost n))
    (fair : ∀ n, ∃ m, n ≤ m ∧ (event m).1 = i) : leadsTo ((P i).view ∘ x) pre post := by
  apply (privateView P i frame).progress law compat x event cost start enabled runs
  intro n
  obtain ⟨m, le, eq⟩ := fair n
  exact ⟨m, le, (event m).2, by simp [privateView, eq]⟩

end FormLang.Architecture.Concurrent
