import FormLang.Stage2.TermUniverseCountable
import FormLang.Stage2.ProofRealizer

/-!
# Independent source replay under explicit cardinal bounds

One interpretation on `Nat` works for all snapshots, jobs and positions.
Its empty and full propositions are denoted by closed kernel terms, not
just by points of the ambient hierarchy. The bounds are hypotheses, not
an existence proof for such a hierarchy. Replay is a check of supplied
data, not a claim that a running guest performed that check.
-/
namespace FormLang.Stage2
open TermKernel

universe u

/-- Instantiate `∀ P : Prop, P` at an empty proposition. Its own emptiness
then makes every realizer a section of the implication from it to itself. -/
theorem TermKernel.Model.closed_extremes {D : Type u} (M : Model D) {e : D}
    (he : M.mem e (M.univ 0)) (empty : ∀ x, ¬ M.mem x e) (ρ : Nat → D) :
    let bot := Term.pi (.sort 0) (.var 1)
    M.mem (M.eval ρ bot) (M.univ 0) ∧ M.mem (M.eval ρ (.pi bot bot)) (M.univ 0) ∧
      (∀ x, ¬ M.mem x (M.eval ρ bot)) ∧ ∀ x, M.mem x (M.eval ρ (.pi bot bot)) := by
  let bot := Term.pi (.sort 0) (.var 1)
  have formed : M.mem (M.eval ρ bot) (M.univ 0) := false_formation.sound .empty
  have none (f : D) (hf : M.mem f (M.eval ρ bot)) : False :=
    empty _ ((false_formation.mem_pi_iff (M := M) (ρ := ρ) .empty .refl f).mp hf e he)
  have top := Model.eval_product (b := bot) (j := 0) formed (fun x hx => (none x hx).elim)
  exact ⟨formed, top.1, none, fun f => (top.2 f).mpr fun x hx => (none x hx).elim⟩

namespace ProofTerms

/-- The raw target need not be assumed closed. Its checked reduct is closed,
so even an unrelated ambient environment gives the same truth value. -/
theorem Realizer.nat_truth {large s p f table i d r entry target witness}
    (row : Realizer large s p f table i d r entry target witness)
    {V : Type u} (H : Sizes V) (ρ : Nat → Nat) (τ : Nat → TermOpenOrder.D (Sizes.Label V)) :
    H.natModel.Holds (H.natModel.eval ρ target) ↔
      H.interpretation.Holds (H.interpretation.eval τ target) := by
  rw [H.natModel.eval_red row.targetRed, H.interpretation.eval_red row.targetRed]
  exact H.nat_truth row.certified.closed.2 ρ τ

end ProofTerms

namespace ProofGate
open ProofTerms CardinalCuts

/-- The model is chosen before the replay. A nonempty job uses a single
ordered frame and table. At each position the raw witness itself inhabits
the raw target, and its application realizes every semantic instance. -/
theorem replay_realizers_of_bounds (κ : Nat → Type u) (inf : ∃ f : Nat → κ 0, Function.Injective f)
    (step : ∀ i, Smaller (κ i) (κ (i+1)))
    (regular : ∀ i {A : Type u} {B : A → Type u}, Smaller A (κ i) →
      (∀ x, Smaller (B x) (κ i)) → Smaller (Sigma B) (κ i))
    (strong : ∀ i {A : Type u}, Smaller A (κ i) → Smaller (A → Prop) (κ i)) :
    let H := (ofBounds κ inf step regular strong).sizes
    ∃ N : Model Nat,
      (∀ ρ, let bot := Term.pi (.sort 0) (.var 1)
        N.mem (N.eval ρ bot) (N.univ 0) ∧ N.mem (N.eval ρ (.pi bot bot)) (N.univ 0) ∧
          (∀ x, ¬ N.mem x (N.eval ρ bot)) ∧ ∀ x, N.mem x (N.eval ρ (.pi bot bot))) ∧
      ∀ {large files s t}, replay large files s t = true →
        ∃ p, From large files p ∧ ProofJobs.decode large t.count t.bytes = some p.emit ∧
          s.source = p.source.program ∧ ((lines p = [] ∧ t.terms = none) ∨
            ∃ f table, OrderedRun large s p t.terms f table ∧
              ∀ {i : Nat} {d}, (lines p)[i]? = some d → ∃ r entry target witness,
                Realizer large s p f table i d r entry target witness ∧
                N.Satisfies ⟨r.kind,entry.level,target,witness⟩ ∧
                (∀ ρ τ, N.Holds (N.eval ρ target) ↔
                  H.interpretation.Holds (H.interpretation.eval τ target)) ∧
                ∀ {a b}, Conv target (.pi a b) → ∀ ρ x, N.mem x (N.eval ρ a) →
                  N.mem (N.app (N.eval ρ witness) x) (N.eval (Model.push x ρ) b) ∧
                    (r.kind = .thm → N.Holds (N.eval (Model.push x ρ) b))) := by
  let H := (ofBounds κ inf step regular strong).sizes
  obtain ⟨_, _, he, _, empty, _⟩ := H.nat_nontrivial
  refine ⟨H.natModel, H.natModel.closed_extremes he empty, ?_⟩
  intro large files s t yes
  obtain ⟨p, src, wire, program, job⟩ := replay_realizers yes
  refine ⟨p, src, wire, program, ?_⟩
  rcases job with noTerms | ⟨f, table, run⟩
  · exact .inl noTerms
  refine .inr ⟨f, table, run, ?_⟩
  intro i d pos
  obtain ⟨r, entry, target, witness, row⟩ := run.atIndex pos
  exact ⟨r, entry, target, witness, row, row.semantic H.natModel, row.nat_truth H,
    fun view => row.specialize H.natModel view⟩

end ProofGate
end FormLang.Stage2
