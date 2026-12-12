import FormLang.Architecture

/-! Compositional refinement for interleaved compiled calls. The unit of atomicity
is a completed call, NOT an instruction. The optional event label represents a
hidden action for one observer, not a free machine transition. -/
namespace FormLang.Architecture
open Isa Sys

namespace Concurrent
variable {I S A : Type}

/-- Each component observes a projection of the same concrete machine. It must
accept every other component's interference, even if its own state changes. -/
structure Component (S A : Type) where
  spec : Spec S A
  view : MSt → S
  impl : Certified spec view
  rely : S → S → Prop
  stable : ∀ s t, spec.safe s → rely s t → spec.safe t

abbrev System (I S A : Type) := I → Component S A
variable (P : System I S A)

def Safe (s : MSt) := ∀ i, (P i).spec.safe ((P i).view s)
def Init (s : MSt) := ∀ i, (P i).spec.init ((P i).view s)

def Enabled (s : MSt) (e : I × A) := (P e.1).spec.enabled ((P e.1).view s) e.2

def Step (s : MSt) (e : I × A) (t : MSt) (c : Cost Res) :=
  Run (P e.1).impl.program s e.2 t c

def Compatible : Prop := ∀ s e t c, Safe P s → Enabled P s e → Step P s e t c →
  ∀ j, j ≠ e.1 → (P j).rely ((P j).view s) ((P j).view t)

/-- Compose as another M5 specification. Foreign steps are not required to
stutter: the rely conditions can admit shared-state updates. -/
def composed : Spec MSt (I × A) where
  init := Init P
  safe := Safe P
  enabled := Enabled P
  next s e t c :=
    (P e.1).spec.next ((P e.1).view s) e.2 ((P e.1).view t) c ∧
    ∀ j, j ≠ e.1 → (P j).rely ((P j).view s) ((P j).view t)
  initial _ h i := (P i).spec.initial _ (h i)
  preserve s e t c hs he hn j := by
    by_cases hj : j = e.1
    · subst j; exact (P e.1).spec.preserve _ _ _ _ (hs e.1) he hn.1
    · exact (P j).stable _ _ (hs j) (hn.2 j hj)

def link (h : Compatible P) : Certified (composed P) id where
  program e := (P e.1).impl.program e.2
  checked s e hs he := by
    obtain ⟨t, c, ev, post⟩ := (P e.1).impl.checked s e.2 (hs e.1) he
    exact ⟨t, c, ev, post, h s e t c hs he (sys_correct _ ev)⟩

/-- A proof of stuttering refinement rather than an assertion that a hidden
step never runs. Costs are retained even for the hidden events. -/
structure Observer (P : System I S A) (V B : Type) where
  spec : Spec V B
  view : MSt → V
  label : I × A → Option B
  initial : ∀ s, Init P s → spec.init (view s)
  simulate : ∀ s e t c, Safe P s → Enabled P s e → (composed P).next s e t c →
    match label e with
    | none => view t = view s
    | some b => spec.enabled (view s) b ∧ spec.next (view s) b (view t) c

variable {P} {V B : Type} (O : Observer P V B)

theorem Observer.trace (compat : Compatible P) (x : Trace MSt) (event : Nat → I × A)
    (cost : Nat → Cost Res) (start : Init P (x 0))
    (enabled : ∀ n, Enabled P (x n) (event n))
    (runs : ∀ n, Step P (x n) (event n) (x (n+1)) (cost n)) :
    ∀ n, Safe P (x n) ∧ O.spec.safe (O.view (x n)) ∧
      match O.label (event n) with
      | none => O.view (x (n+1)) = O.view (x n)
      | some b => O.spec.enabled (O.view (x n)) b ∧
          O.spec.next (O.view (x n)) b (O.view (x (n+1))) (cost n) := by
  have global := (link P compat).checked.trace x event cost start enabled runs
  have sim := fun n => O.simulate _ _ _ _ (global n).1 (enabled n) (global n).2
  intro n
  refine ⟨(global n).1, ?_, sim n⟩
  induction n with
  | zero => exact O.spec.initial _ (O.initial _ start)
  | succ n ih =>
    have h := sim n
    cases he : O.label (event n) with
    | none => simp only [he, id_eq] at h; rw [h]; exact ih
    | some b =>
      simp only [he, id_eq] at h
      exact O.spec.preserve _ _ _ _ ih h.1 h.2

/-- Progress across stutters requires an unbounded supply of visible steps.
`clock` counts completed visible steps; no finite bound on hidden delay is assumed. -/
theorem leadsTo_stutter {y : Trace V} {pre post : V → Prop}
    (h : leadsTo y pre post) (clock : Nat → Nat)
    (unit : ∀ n, clock (n+1) = clock n ∨ clock (n+1) = clock n + 1)
    (live : ∀ n k, ∃ m, n ≤ m ∧ k ≤ clock m) : leadsTo (y ∘ clock) pre post := by
  intro n hn
  obtain ⟨k, hnk, hk⟩ := h (clock n) hn
  obtain ⟨m, hnm, hm⟩ := live n k
  have hit : ∃ j, n ≤ j ∧ clock j = k := by
    induction hnm with
    | refl => exact ⟨n, Nat.le_refl _, by omega⟩
    | @step j hj ih =>
      by_cases he : k ≤ clock j
      · exact ih he
      · have := unit j; change k ≤ clock (j+1) at hm; exact ⟨j+1, Nat.le.step hj, by omega⟩
  obtain ⟨j, hj, eq⟩ := hit
  exact ⟨j, hj, by simpa [eq] using hk⟩
end Concurrent
end FormLang.Architecture
