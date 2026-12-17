import FormLang.Stage2.TermUniverseCoherent

/-!
# Every small code is joined inside its type to an independent name

The two directions have different dependencies. Producing a representative
uses only constructors of `Name`, and does not mention the scalar semantics.
To prove that the names themselves work requires the external correctness of
all dependent tables, including those with mixed result arities.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent

open Palette OrderedAlgebra

variable {x y a b : D} {X Y : Form} {A : Test} {P : Prop}

theorem scalar_name (P : Prop) : ∃ z, Name z (scalar P) := by
  by_cases hp : P
  · have e : P = (true = true) := propext ⟨fun _ => rfl, fun _ => hp⟩
    rw [e]
    exact ⟨_, .atom true⟩
  · have e : P = (false = true) := propext ⟨fun p => False.elim (hp p), fun e => nomatch e⟩
    rw [e]
    exact ⟨_, .atom false⟩

theorem Small.name (h : Small x X) : ∃ z, Name z X := by
  induction h with
  | atom v => exact ⟨_, .atom v⟩
  | prop => exact ⟨_, .prop⟩
  | void =>
    have e : scalar (true = true) = some Test.full := scalar_yes rfl
    exact ⟨_, e ▸ Name.atom true⟩
  | @pi _ _ T B _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨_, .pi (b := fun i => Classical.choose (ik i)) ha (fun i => Classical.choose_spec (ik i))⟩
  | over => exact scalar_name _
  | branch _ _ _ ih | join _ _ ih _ => exact ih

private theorem route_ok {i : A.V} {f : A.V → D} {B : A.V → Form}
    (sound : A.Sound Truth) (good : ∀ j, Small (f j) (B j))
    (hx : A.index Truth x i) (vs : List A.V) (hi : i ∈ vs) :
    Small (route A f vs x) (B i) := by
  induction vs with
  | nil => contradiction
  | cons j vs ih =>
    rw [route]
    have check := sound.check hx j
    by_cases eq : i = j
    · subst j
      have yes : Truth (A.check i x) (true = true) := by
        rw [show (true = true) = (i = i) from propext ⟨fun _ => rfl, fun _ => rfl⟩]
        exact check
      exact .branch (v := true) yes (good i)
    · have no : Truth (A.check j x) (false = true) := by
        rw [show (false = true) = (i = j) from propext ⟨(fun e => nomatch e), fun e => False.elim (eq e)⟩]
        exact check
      exact .branch (v := false) no (ih ((List.mem_cons.mp hi).resolve_left eq))

theorem dispatch_ok {i : A.V} {f : A.V → D} {B : A.V → Form}
    (sound : A.Sound Truth) (good : ∀ j, Small (f j) (B j)) (hx : A.index Truth x i) :
    Small (app (dispatch A f) x) (B i) := by
  rw [dispatch, app_lam (route_cont A f _)]
  exact route_ok sound good hx _ (A.stock.covers i)

theorem Name.small (h : Name x X) : Small x X := by
  induction h with
  | atom v => exact .atom v
  | prop => exact .prop
  | @pi a T b B _ _ ih ik =>
    have sound : T.Sound Truth := ih.correct
    exact .pi ih (fun i => dispatch_ok sound ik (sound.probe i))

def Codes (x : D) : Prop := ∃ X, Small x X

theorem Named.codes (h : Named x) : Codes x := by
  obtain ⟨X, n⟩ := h
  exact ⟨X, n.small⟩

/-- A typed bridge. No claim that an arbitrary realizer, or even an
arbitrary *scalar value*, is computably convertible to its name. -/
theorem Codes.cover (h : Codes x) : ∃ y, Named y ∧ Codes (unionD x y) := by
  obtain ⟨X, s⟩ := h
  obtain ⟨y, n⟩ := s.name
  exact ⟨y, ⟨X, n⟩, X, .join s n.small⟩

/-- For every possible test and every realizer, any sorted output in
an arbitrary family shares its interpretation with some named output. -/
theorem Codes.transfer {Z : Sort _} {F : D → Z}
    (agree : ∀ {x y}, Codes x → Codes y → x ≤ y → F x = F y) (h : Codes x) :
    ∃ y, Named y ∧ F x = F y := by
  obtain ⟨y, n, u⟩ := h.cover
  exact ⟨y, n, (agree h u (into_union_left _ _)).trans
    (agree n.codes u (into_union_right _ _)).symm⟩

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent
