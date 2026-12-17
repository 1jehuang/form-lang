import FormLang.Stage2.TermUniverseSigns

/-!
# Exact positive levels

Each stage adds one sort code, the common point, and all products whose
positive output level computes to this stage. The prior graphs are used
as premises without copying codes up to the new level. Consequently a
positive universe contains no false scalar forced in by cumulativity.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded

open OrderedAlgebra SeparatedAlgebra

abbrev Scalar (x : D) (P : Prop) := Signal x (.scalar P)

theorem coherent : Coherent Scalar where
  atom := .atom
  arrow := by
    intro x y P Q p q
    exact Signal.imp p fun _ _ => by rw [appK]; exact q
  agree := Signal.agree
  union := .join

/-- `prior` retains the original level index of its premise. -/
inductive Stage (n : Nat) (B : Nat → Graph D) : Nat → Graph D where
  | prior {m a X} : m ≤ n → B m a X → Stage n B m a X
  | point : Stage n B (n+1) (bit true) (fun _ => True)
  | sort : Stage n B (n+1) (instanceD.univ n) (carrier (B n))
  | pi {i j a b X} {Y : D → D → Prop} : j ≠ 0 → max i j = n+1 →
      Stage n B i a X → (∀ x, X x → Stage n B j (app b x) (Y x)) →
      Stage n B (n+1) (pair a b) (instanceD.sections X Y)

def tower : Nat → Nat → Graph D
  | 0 => fun _ a X => ∃ P, Scalar a P ∧ X = fun _ => P
  | n+1 => Stage n (tower n)

def atLevel (i : Nat) := tower i i

def codes (i : Nat) := carrier (atLevel i)

variable {a b x : D} {X : D → Prop} {Y : D → D → Prop} {n i j : Nat}

theorem stage_bound (h : tower (n+1) i a X) : i ≤ n+1 := by
  cases h with
  | prior le => exact Nat.le_succ_of_le le
  | point | sort | pi => exact Nat.le_refl _

theorem retain (le : i ≤ n) (h : atLevel i a X) : tower n i a X := by
  induction le with
  | refl => exact h
  | step l ih => exact Stage.prior l ih

theorem atLevel_point : atLevel (n+1) (bit true) (fun _ => True) := Stage.point

theorem atLevel_sort : atLevel (n+1) (instanceD.univ n) (codes n) := Stage.sort

theorem atLevel_pi (pos : j ≠ 0) (dom : atLevel i a X)
    (fam : ∀ x, X x → atLevel j (app b x) (Y x)) :
    atLevel (max i j) (pair a b) (instanceD.sections X Y) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (show max i j ≠ 0 by omega)
  rw [e]
  exact Stage.pi pos e (retain (n := n+1) (by omega) dom) (fun x hx => retain (n := n+1) (by omega) (fam x hx))

theorem point (n : Nat) : codes n (bit true) := by
  cases n with
  | zero => exact ⟨_, _, .atom true, rfl⟩
  | succ => exact ⟨_, atLevel_point⟩

theorem scalar_universe : codes 0 = Simple.Has Scalar .prop := by
  exact funext fun _ => propext ⟨fun ⟨_, P, p, _⟩ => ⟨P, p⟩,
    fun ⟨P, p⟩ => ⟨_, P, p, rfl⟩⟩

theorem lower (hx : (Window.high n).must x) : codes (n+1) x := by
  rcases hx with rfl | rfl | ⟨b, rfl⟩
  · exact point _
  · exact ⟨_, atLevel_sort⟩
  · have h : atLevel 0 (bit false) (fun _ => false = true) := ⟨_, .atom false, rfl⟩
    refine ⟨_, atLevel_pi (j := n+1) (Y := fun _ _ => True) (Nat.succ_ne_zero _) h ?_⟩
    exact fun _ e => False.elim (Bool.false_ne_true e)

theorem upper (hx : codes (n+1) x) : (Window.high n).may x := by
  obtain ⟨X, hx⟩ := hx
  change Stage n (tower n) (n+1) x X at hx
  cases hx with
  | prior le => exact False.elim (Nat.not_succ_le_self _ le)
  | point => exact .inl rfl
  | sort => exact .inr (.inl rfl)
  | pi => exact .inr (.inr ⟨_, _, rfl⟩)

theorem universe_sort : codes j (instanceD.univ i) ↔ j = i+1 := by
  constructor
  · intro h
    cases j with
    | zero =>
      obtain ⟨_, _, p, _⟩ := h
      exact False.elim (p.not_sort (.inl (le_refl _)))
    | succ j =>
      rcases upper h with e | e | ⟨_, _, e⟩
      · exact False.elim (base.univ_ne_top _ e)
      · cases base.univ_inj e; rfl
      · exact False.elim (base.prod_ne_univ _ _ _ e.symm)
  · rintro rfl
    exact ⟨_, atLevel_sort⟩

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded
