import FormLang.Stage2.TermModelAlgebra

/-!
# A model-independent obstruction to interpreting all codes by inversion

Propositions can name represented predicates by quantifying them over
`Prop`. In a model with an empty proposition, no represented operation on
propositions can recover even the **truth of the diagonal instance** of
every predicate so named. In particular, if the algebra has a destructor
which recovers the family from a raw product, there must be propositions
on which applying that destructor and evaluating at the input goes wrong.
This is a necessity theorem for any `Model`, not an assumption of inversion.
-/
namespace FormLang.Stage2.TermKernel.Model

universe u
variable {D : Type u} (M : Model D)

/-- A represented family of propositions, with no requirement off `a`. -/
def PredicateOn (a b : D) : Prop := ∀ x, M.mem x a → M.mem (M.app b x) (M.univ 0)

/-- `x ↦ (d x → e)`, expressed just with the model operations. -/
def against (e d : D) : D :=
  M.app (M.app M.S (M.app (M.app M.S (M.app M.K M.prodCode)) d))
    (M.app M.K (M.app M.K e))

theorem app_against (e d x : D) : M.app (M.against e d) x = M.prod (M.app d x) (M.app M.K e) := by
  rw [against, M.appS, M.appS, M.appK, M.appK]
  rfl

variable {M} {a b d e q x : D}

/-- A uniform refutation of an inhabited input would supply an element
of `e`. The other direction uses the *same* realizer at all inputs. -/
theorem refute_iff (he : M.mem e (M.univ 0)) (empty : ∀ r, ¬ M.mem r e)
    (hq : M.mem q (M.univ 0)) :
    M.Holds (M.prod q (M.app M.K e)) ↔ ¬ M.Holds q := by
  have fam : M.PredicateOn q (M.app M.K e) := fun y _ => by rw [M.appK]; exact he
  obtain ⟨formed, spec⟩ := M.product hq (j := 0) fam
  constructor
  · rintro ⟨_, r, hr⟩ ⟨_, y, hy⟩
    have bad := (spec r).mp hr y hy
    rw [M.appK] at bad
    exact empty _ bad
  · exact fun no => ⟨formed, M.K, (spec _).mpr fun y hy => False.elim (no ⟨hq, y, hy⟩)⟩

/-- Every represented predicate has a represented pointwise opponent.
No extensionality of membership or bivalence of *codes* is assumed. -/
theorem oppose (he : M.mem e (M.univ 0)) (empty : ∀ r, ¬ M.mem r e)
    (typed : M.PredicateOn a d) : M.PredicateOn a (M.against e d) ∧
      ∀ x, M.mem x a → ¬ (M.Holds (M.app d x) ↔ M.Holds (M.app (M.against e d) x)) := by
  constructor
  · intro y hy
    rw [M.app_against]
    exact (M.product (typed y hy) (j := 0) (fun _ _ => by rw [M.appK]; exact he)).1
  · intro y hy eq
    rw [M.app_against, refute_iff he empty (typed y hy)] at eq
    have no : ¬ M.Holds (M.app d y) := fun p => eq.mp p p
    exact no (eq.mpr no)

/-- In particular the opponent itself has a proposition code, obtained
by the unrestricted, impredicative product rule. -/
theorem no_diagonal (he : M.mem e (M.univ 0)) (empty : ∀ r, ¬ M.mem r e)
    (typed : M.PredicateOn (M.univ 0) d) :
    ∃ b, M.PredicateOn (M.univ 0) b ∧ M.mem (M.prod (M.univ 0) b) (M.univ 0) ∧
      ¬ (M.Holds (M.app d (M.prod (M.univ 0) b)) ↔ M.Holds (M.app b (M.prod (M.univ 0) b))) := by
  obtain ⟨valid, diff⟩ := oppose he empty typed
  have formed := (M.product (M.successor 0) (j := 0) valid).1
  exact ⟨_, valid, formed, diff _ formed⟩

/-- Even a partial diagonal operation, correct only on names of typed
families, has an out-of-universe result on some proposition. -/
theorem diagonal_escape (he : M.mem e (M.univ 0)) (empty : ∀ r, ¬ M.mem r e)
    (recover : ∀ b, M.PredicateOn (M.univ 0) b →
      M.app d (M.prod (M.univ 0) b) = M.app b (M.prod (M.univ 0) b)) :
    ∃ p, M.mem p (M.univ 0) ∧ ¬ M.mem (M.app d p) (M.univ 0) := by
  apply Classical.byContradiction
  intro all
  have typed : M.PredicateOn (M.univ 0) d := fun p hp =>
    Classical.byContradiction fun no => all ⟨p, hp, no⟩
  obtain ⟨f, hf, _, diff⟩ := no_diagonal he empty typed
  exact diff (Iff.of_eq (congrArg M.Holds (recover f hf)))

end FormLang.Stage2.TermKernel.Model
