import FormLang.Architecture.Grammar
import FormLang.Architecture.Prune
import FormLang.Architecture.Workload

namespace FormLang.Architecture.Synthesis
open Isa
variable {A I S : Type} {D : Spec S A} {view : MSt → S}

namespace Family
variable (F : Family I D view)

/-- Workload search using only the branches which survive certified pruning. -/
def search (work : List A) (allow : I → Bool) (seed : List I)
    (bs : List (Branch (fun i => F.totalPrice i work))) :=
  F.workloadFrontier work allow (Branch.prune allow seed bs)

theorem search_exact (work : List A) (allow : I → Bool) (seed : List I)
    (bs : List (Branch (fun i => F.totalPrice i work))) (i : I) :
    i ∈ F.search work allow seed bs ↔
    i ∈ F.workloadFrontier work allow (seed ++ Branch.exhaustive bs) := by
  unfold search
  rw [F.mem_workloadFrontier_iff, F.mem_workloadFrontier_iff]
  exact Branch.equivalent allow seed bs i

/-- Compile the chosen workload with membership evidence, retaining both the
search guarantee and the ISA run even when no skipped branch was expanded. -/
theorem selected {work : List A} {allow : I → Bool} {seed : List I}
    {bs : List (Branch (fun i => F.totalPrice i work))} {i : I}
    (win : i ∈ F.search work allow seed bs) (s : MSt) (hs : D.safe (view s))
    (ha : EnabledWorkload D (view s) work) :
    let code := compile (F.workloadCode i work)
    allow i = true ∧
    (∀ j ∈ seed ++ Branch.exhaustive bs, allow j = true →
      ¬ Dominates (F.totalPrice j work) (F.totalPrice i work)) ∧
    ∃ t, Steps code 0 s code.length t (F.totalPrice i work) ∧ D.safe (view t) := by
  obtain ⟨_, ok, best⟩ := F.mem_workloadFrontier_iff.mp ((F.search_exact ..).mp win)
  exact ⟨ok, best, F.compiled_workload i s work hs ha⟩
end Family

namespace Grammar
variable [DecidableEq A] (F : Family I D view)

/-- The minimum can come from different plans on different resources. The
fallback handles an empty production without inventing an infinite price. -/
def minimum (cost : I → Nat) (fallback : I) : List I → Nat
  | [] => cost fallback
  | i :: is => min (cost i) (minimum cost fallback is)

theorem minimum_le (cost : I → Nat) (fallback : I) (is : List I) {i : I} (h : i ∈ is) :
    minimum cost fallback is ≤ cost i := by
  induction is with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

/-- Fix the first production and optimistically price every remaining action.
Repeated uses of the same action are charged each time. -/
def estimate (rules : A → List I) (base : A → I) (a : A) (i : I) : List A → Cost Res
  | [] => 0
  | b :: bs =>
    let cost := if b = a then F.price i b else
      ⟨fun r => minimum (fun j => (F.price j b).get r) (base b) (rules b)⟩
    cost + estimate rules base a i bs

theorem estimate_le (rules : A → List I) (base : A → I) (a : A) (i : I)
    (work : List A) (p : A → I) (ok : ∀ b ∈ work, b ≠ a → p b ∈ rules b) :
    estimate F rules base a i work ≤ F.mix.totalPrice (put a i p) work := by
  induction work with
  | nil => exact Cost.le_refl _
  | cons b bs ih =>
    rw [estimate, Family.totalPrice]
    apply Cost.add_le_add _ (ih fun x hx => ok x (by simp [hx]))
    by_cases h : b = a
    · subst b; simp only [↓reduceIte, Family.mix, put]; exact Cost.le_refl _
    · simp only [h, ↓reduceIte, Family.mix, put]
      exact fun _ => minimum_le _ _ _ (ok b (by simp) h)

def remaining (a : A) (work : List A) := work.eraseDups.filter (· != a)

def branches (rules : A → List I) (base : A → I) (a : A) (work : List A) :
    List (Branch (fun p => F.mix.totalPrice p work)) :=
  (rules a).map fun i => {
    floor := estimate F rules base a i work
    expand := fun _ => (generate rules base (remaining a work)).map (put a i)
    lower := by
      intro q h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact estimate_le F rules base a i work p fun b hb ne =>
        ((mem_generate ..).mp hp).1 b (by simp [remaining, hb, ne]) }

theorem exhaustive_eq (rules : A → List I) (base : A → I) (a : A) (work : List A) :
    Branch.exhaustive (branches F rules base a work) =
    generate rules base (a :: remaining a work) := by
  simp [Branch.exhaustive, branches, generate, List.flatMap_map]

/-- Splitting at any observed action covers exactly the discovered language. -/
theorem mem_exhaustive [DecidableEq I] (examples : List (A → I)) (base : A → I)
    {a : A} {work : List A} (ha : a ∈ work) (p : A → I) :
    p ∈ Branch.exhaustive (branches F (learn examples) base a work) ↔
    p ∈ discover examples base work := by
  have same : ∀ b, b ∈ a :: remaining a work ↔ b ∈ work.eraseDups := by
    intro b
    by_cases e : b = a
    · simp [e, ha]
    · simp [remaining, e]
  rw [exhaustive_eq, discover, mem_generate, mem_generate]
  simp only [same]

/-- Seeds are explicit extra candidates. A rejected seed cannot prune anything. -/
def solve [DecidableEq I] (examples : List (A → I)) (base : A → I) (work : List A)
    (allow : (A → I) → Bool) (seed : List (A → I)) : List (A → I) :=
  match work with
  | [] => F.mix.workloadFrontier [] allow (seed ++ [base])
  | a :: as => F.mix.search (a :: as) allow seed (branches F (learn examples) base a (a :: as))

theorem solve_exact [DecidableEq I] (examples : List (A → I)) (base : A → I) (work : List A)
    (allow : (A → I) → Bool) (seed : List (A → I)) (p : A → I) :
    p ∈ solve F examples base work allow seed ↔
    p ∈ F.mix.workloadFrontier work allow (seed ++ discover examples base work) := by
  cases work with
  | nil => rfl
  | cons a as =>
    rw [solve, Family.search_exact, Family.mem_workloadFrontier_iff, Family.mem_workloadFrontier_iff]
    simp only [List.mem_append, mem_exhaustive F examples base (show a ∈ a :: as by simp)]

/-- Public extraction guarantee, including the empty workload. -/
theorem solve_compiled [DecidableEq I] {examples : List (A → I)} {base : A → I}
    {work : List A} {allow : (A → I) → Bool} {seed : List (A → I)} {p : A → I}
    (win : p ∈ solve F examples base work allow seed) (s : MSt) (hs : D.safe (view s))
    (ha : Family.EnabledWorkload D (view s) work) :
    let code := compile (F.mix.workloadCode p work)
    allow p = true ∧ (∀ q ∈ seed ++ discover examples base work, allow q = true →
      ¬ Dominates (F.mix.totalPrice q work) (F.mix.totalPrice p work)) ∧
    ∃ t, Steps code 0 s code.length t (F.mix.totalPrice p work) ∧ D.safe (view t) := by
  obtain ⟨_, ok, best⟩ := F.mix.mem_workloadFrontier_iff.mp ((solve_exact F ..).mp win)
  exact ⟨ok, best, F.mix.compiled_workload p s work hs ha⟩
end Grammar
end FormLang.Architecture.Synthesis
