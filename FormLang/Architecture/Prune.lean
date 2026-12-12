import FormLang.Architecture.Synthesis

/-! Proof-carrying branch bounds. `expand` is a thunk: skipping a branch does
not build its candidates, and the evidence for its bound is erased. -/
namespace FormLang.Architecture.Synthesis
open Isa
variable {I : Type} {score : I → Cost Res}

structure Branch (score : I → Cost Res) where
  floor : Cost Res
  expand : Unit → List I
  lower : ∀ i ∈ expand (), floor ≤ score i

namespace Branch
variable (allow : I → Bool)

def exhaustive (bs : List (Branch score)) := bs.flatMap (fun b => b.expand ())

def skip (seed : List I) (b : Branch score) : Bool :=
  seed.any fun i => allow i && beats (score i) b.floor

/-- Keep the seed and every branch not strictly beaten by an allowed seed.
Never prune ties. Seed entries are also tested against later discoveries. -/
def prune (seed : List I) (bs : List (Branch score)) : List I :=
  seed ++ exhaustive (bs.filter fun b => !(skip allow seed b))

theorem subset {seed : List I} {bs : List (Branch score)} {i : I}
    (h : i ∈ prune allow seed bs) : i ∈ seed ++ exhaustive bs := by
  simp only [prune, exhaustive, List.mem_append, List.mem_flatMap, List.mem_filter] at h ⊢
  rcases h with h | ⟨b, ⟨hb, _⟩, hi⟩
  · exact .inl h
  · exact .inr ⟨b, hb, hi⟩

theorem retained_or_beaten {seed : List I} {bs : List (Branch score)} {i : I}
    (h : i ∈ seed ++ exhaustive bs) : i ∈ prune allow seed bs ∨
    ∃ k ∈ prune allow seed bs, allow k = true ∧ Dominates (score k) (score i) := by
  simp only [prune, exhaustive, List.mem_append, List.mem_flatMap, List.mem_filter] at h ⊢
  rcases h with h | ⟨b, hb, hi⟩
  · exact .inl (.inl h)
  cases he : skip allow seed b with
  | false => exact .inl (.inr ⟨b, ⟨hb, by simp [he]⟩, hi⟩)
  | true =>
    simp only [skip, List.any_eq_true, Bool.and_eq_true, beats_iff] at he
    obtain ⟨k, hk, ok, le, r, lt⟩ := he
    have bound := b.lower i hi
    exact .inr ⟨k, .inl hk, ok, Cost.le_trans le bound, r, Nat.lt_of_lt_of_le lt (bound r)⟩

/-- Applicable to both single-action and workload prices. -/
theorem equivalent (seed : List I) (bs : List (Branch score)) (i : I) :
    (i ∈ prune allow seed bs ∧ allow i = true ∧
      ∀ j ∈ prune allow seed bs, allow j = true → ¬ Dominates (score j) (score i)) ↔
    (i ∈ seed ++ exhaustive bs ∧ allow i = true ∧
      ∀ j ∈ seed ++ exhaustive bs, allow j = true → ¬ Dominates (score j) (score i)) := by
  constructor
  · rintro ⟨hi, ok, best⟩
    refine ⟨subset allow hi, ok, ?_⟩
    intro j hj good dom
    rcases retained_or_beaten allow hj with h | ⟨k, hk, permit, le, _⟩
    · exact best j h good dom
    obtain ⟨bound, r, lt⟩ := dom
    exact best k hk permit ⟨Cost.le_trans le bound, r, Nat.lt_of_le_of_lt (le r) lt⟩
  · rintro ⟨hi, ok, best⟩
    refine ⟨?_, ok, fun j hj => best j (subset allow hj)⟩
    rcases retained_or_beaten allow hi with h | ⟨k, hk, permit, dom⟩
    · exact h
    exact False.elim (best k (subset allow hk) permit dom)
end Branch

theorem Family.prune_exact {S A : Type} {D : Spec S A} {view : MSt → S}
    (F : Family I D view) (a : A) (allow : I → Bool) (seed : List I)
    (bs : List (Branch (fun i => F.price i a))) (i : I) :
    i ∈ F.frontier a allow (Branch.prune allow seed bs) ↔
    i ∈ F.frontier a allow (seed ++ Branch.exhaustive bs) := by
  rw [F.mem_frontier, F.mem_frontier]
  exact Branch.equivalent allow seed bs i
end FormLang.Architecture.Synthesis
