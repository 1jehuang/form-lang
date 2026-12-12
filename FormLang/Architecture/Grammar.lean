import FormLang.Architecture.Synthesis

/-! Infer an action grammar from examples of complete designs. Each production
chooses an implementation for one action; unobserved actions use a fallback.
Choices may be recombined because all share the same abstract state invariant,
enabling conditions and observation map. No runtime dispatch is generated. -/
namespace FormLang.Architecture.Synthesis
open Isa
variable {A I S : Type} {D : Spec S A} {view : MSt → S}

/-- A policy selects code at generation time. Every policy is safe, not just
those seen during training. -/
def Family.mix (F : Family I D view) : Family (A → I) D view where
  build f := {
    program := fun a => (F.build (f a)).program a
    checked := fun s a => (F.build (f a)).checked s a }
  price f a := F.price (f a) a
  exactCost f s a := F.exactCost (f a) s a

namespace Grammar
variable [DecidableEq A]

def put (a : A) (i : I) (p : A → I) : A → I := fun b => if b = a then i else p b

/-- Infer the productions from observed implementations, not an enumerated list
of composite designs. Duplicate alternatives and repeated actions are collapsed. -/
def learn [DecidableEq I] (examples : List (A → I)) (a : A) : List I :=
  (examples.map (fun p => p a)).eraseDups

def generate (rules : A → List I) (fallback : A → I) : List A → List (A → I)
  | [] => [fallback]
  | a :: as =>
    let rest := generate rules fallback as
    (rules a).flatMap fun i => rest.map (put a i)

/-- Exact language recognized by the inferred grammar. No duplicate action
precondition is necessary: every position draws from the same productions. -/
theorem mem_generate (rules : A → List I) (base : A → I) (as : List A) (p : A → I) :
    p ∈ generate rules base as ↔
    (∀ a ∈ as, p a ∈ rules a) ∧ (∀ a, a ∉ as → p a = base a) := by
  induction as generalizing p with
  | nil => simp [generate, funext_iff]
  | cons a as ih =>
    simp only [generate, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨i, hi, q, hq, rfl⟩
      obtain ⟨ok, other⟩ := (ih q).mp hq
      constructor
      · intro b hb
        by_cases e : b = a
        · subst b; simpa [put] using hi
        · simpa [put, e] using ok b ((List.mem_cons.mp hb).resolve_left e)
      · intro b hb
        simp only [List.mem_cons, not_or] at hb
        simpa [put, hb.1] using other b hb.2
    · rintro ⟨ok, other⟩
      refine ⟨p a, ok a (by simp), fun b => if b ∈ as then p b else base b, (ih _).mpr ?_, ?_⟩
      · exact ⟨fun b hb => by simpa [hb] using ok b (by simp [hb]), fun b hb => by simp [hb]⟩
      · funext b
        by_cases e : b = a
        · simp [put, e]
        by_cases hb : b ∈ as
        · simp [put, e, hb]
        simp [put, e, hb, other b (by simp [e, hb])]

def discover [DecidableEq I] (examples : List (A → I)) (base : A → I) (work : List A) :=
  generate (learn examples) base work.eraseDups

theorem mem_discover [DecidableEq I] (examples : List (A → I)) (base : A → I)
    (work : List A) (p : A → I) : p ∈ discover examples base work ↔
    (∀ a ∈ work, ∃ q ∈ examples, q a = p a) ∧ (∀ a, a ∉ work → p a = base a) := by
  simp [discover, mem_generate, learn]
end Grammar
end FormLang.Architecture.Synthesis
