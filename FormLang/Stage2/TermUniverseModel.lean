import FormLang.Stage2.TermUniverseUniform
import FormLang.Stage2.TermOpenAlgebraOrderedInstance
import FormLang.Stage2.TermModel

/-!
# An extensional model from a set-size hierarchy

`Sizes.interpretation` supplies the operations and **all** laws of the
unchanged `Model` interface. It uses the concrete ordered algebra of
neutral heads, not a membership or model assumption. The input `Sizes V`
is a set-theoretic hypothesis, including closure under small indexed
sums and powers and a successor bound. This file does not assert that
such a hierarchy exists in Lean.
-/
namespace FormLang.Stage2.TermKernel.Sizes

universe u
variable {V R : Type u} [LE R] (H : Sizes V) (L : NeutralOrder R (Label V))

def model : Model R where
  app := L.app
  K := L.K
  S := L.S
  appK := L.appK
  appS := L.appS
  extensional := L.extensional
  univ i := L.atom (.sort i)
  prodCode := L.atom .pi
  mem := H.mem L
  successor i := sorted.mpr ⟨_, H.level_univ i, .sort i⟩
  product := product_law

theorem probe_code (A : V) (n : Nat) : H.Code L (probe L (H.univ n) A) A :=
  .neutral (xs := []) (.start _ _)

theorem nontrivial : ∃ e t, (H.model L).mem e ((H.model L).univ 0) ∧
    (H.model L).mem t ((H.model L).univ 0) ∧
    (∀ x, ¬ (H.model L).mem x e) ∧ ∀ x, (H.model L).mem x t := by
  have bot := H.probe_code L H.void 0
  have top := H.probe_code L H.unit 0
  refine ⟨_, _, sorted.mpr ⟨_, .inl rfl, bot⟩, sorted.mpr ⟨_, .inr rfl, top⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, bad⟩ := (mem_iff bot).mp hx
    exact no_void bad
  · exact fun _ => (mem_iff top).mpr ⟨_, real_unit.mpr rfl⟩

/-- No algebra argument remains: these are the real finite-observation
combinators, applied to the label type of the given size hierarchy. -/
def interpretation : Model (TermOpenOrder.D (Label V)) := H.model (TermOpenOrder.algebra _)

include H

theorem exists_model : ∃ (D : Type u) (M : Model D) (e t : D),
    M.mem e (M.univ 0) ∧ M.mem t (M.univ 0) ∧ (∀ x, ¬ M.mem x e) ∧ ∀ x, M.mem x t :=
  ⟨_, H.interpretation, H.nontrivial (TermOpenOrder.algebra _)⟩

/-- Apply the external-model theorem to a real verifier result. The
universal view may be obtained by conversion, not just by syntax. -/
theorem exclude_forall {m : Mode} {words : List Nat} {ds : List Decl} {d : Decl}
    (ok : verifyWith m words = .ok ds) (row : d ∈ ds) (kind : d.kind = .thm) :
    ¬ Conv d.target (.pi (.sort 0) (.var 1)) := by
  intro view
  obtain ⟨e, _, he, _, empty, _⟩ := H.nontrivial (TermOpenOrder.algebra _)
  have falseInstance := verifyWith_forall H.interpretation ok row kind view (fun _ => e) e he
  obtain ⟨r, hr⟩ := falseInstance.2
  exact empty r hr

end FormLang.Stage2.TermKernel.Sizes
