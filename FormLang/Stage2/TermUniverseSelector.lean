import FormLang.Stage2.TermUniversePalette

/-!
# Application-stable symbolic conditionals

A branch operation that merely constructs a formula is insufficient for
a dependent table. The result may be a function, and its arity need not
be the same in the two branches. Here the branch choice reaches all the
way through an arbitrary application spine. At no point does the algebra
have to compute the truth of the condition.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Palette

/-- Both sides are kept. A test can require any finite information about
`p`. All its other input requirements are those of the tested side. -/
def select (p : D) (f : Bool → D) : D where
  has t := ∃ a v i, p.Covers a ∧ t.color = paint a v i ∧ (f v).has (dye i t)
  closed h e := by
    obtain ⟨a, v, i, ha, eq, hit⟩ := e
    exact ⟨a, v, i, ha, h.color_eq.symm.trans eq, (f v).closed (dye_entails i h) hit⟩

variable {p q x y z : D} {f g : Bool → D} {a : List Token} {v : Bool} {t : Token}

def mark (a : List Token) (v : Bool) (t : Token) := dye (paint a v t.color) t

theorem mark_color (a : List Token) (v : Bool) (t : Token) : (mark a v t).color = paint a v t.color :=
  dye_color ..

theorem marked : (select p f).has (mark a v t) ↔ p.Covers a ∧ (f v).has t := by
  constructor
  · rintro ⟨b, w, j, h, eq, hit⟩
    obtain ⟨rfl, rfl, rfl⟩ := paint_inj ((mark_color a v t).symm.trans eq)
    rw [mark, undye] at hit
    exact ⟨h, hit⟩
  · rintro ⟨h, hit⟩
    refine ⟨a, v, t.color, h, mark_color .., ?_⟩
    rw [mark, undye]
    exact hit

theorem selected_high (h : (select p f).has t) : 2 < t.color := by
  obtain ⟨_, _, _, _, eq, _⟩ := h
  rw [eq]
  exact paint_high ..

theorem selected_even (h : (select p f).has t) (n : Nat) : t.color ≠ 2*n+3 := by
  obtain ⟨_, _, _, _, eq, _⟩ := h
  rw [eq]
  exact paint_odd _ _ _ n

theorem app_select (p : D) (f : Bool → D) (z : D) :
    app (select p f) z = select p (fun v => app (f v) z) := by
  apply D.ext
  intro t
  constructor
  · rintro ⟨l, ⟨a, v, i, h, eq, hit⟩, hz⟩
    exact ⟨a, v, i, h, eq, l, hit, hz⟩
  · rintro ⟨a, v, i, h, eq, l, hit, hz⟩
    exact ⟨l, ⟨a, v, i, h, eq, hit⟩, hz⟩

theorem continuous_select {P : D → D} {F : Bool → D → D} (cond : Continuous P)
    (arms : ∀ v, Continuous (F v)) : Continuous (fun x => select (P x) (fun v => F v x)) := by
  rintro x t ⟨a, v, i, ha, eq, hit⟩
  obtain ⟨l, hl, keep⟩ := cond.covers x ha
  obtain ⟨r, hr, hold⟩ := arms v x _ hit
  exact ⟨l ++ r, hl.append hr, fun y hy => ⟨a, v, i, keep y hy.left, eq, hold y hy.right⟩⟩

/-- Applying arbitrary elements, including malformed arguments, never
loses the finite support of the condition. -/
theorem represented (f : Bool → D) : ∃ d, ∀ p, app d p = select p f :=
  ⟨lam (fun p => select p f), app_lam (continuous_select .id (fun v => .const (f v)))⟩

/-- A shield bounds the chosen observations of a possibly joined term.
The finite demand can discard entire selectors with incompatible conditions. -/
def Shield (p : D) (v : Bool) (x y : D) : Prop :=
  ∃ a, p.Covers a ∧ ∀ b, D.point b ≥ D.point a → ∀ t, x.has (mark b v t) → y.has t

namespace Shield

theorem direct (p : D) (v : Bool) (q : D) (f : Bool → D) : Shield p v (select q f) (f v) :=
  ⟨[], (fun _ h => nomatch h), fun _ _ _ h => (marked.mp h).2⟩

theorem incompatible (bad : ¬ p ≤ q) : Shield p v (select q f) y := by
  obtain ⟨t, ht, miss⟩ : ∃ t, p.has t ∧ ¬ q.has t := by
    apply Classical.byContradiction
    exact fun no => bad (fun {t} h => Classical.byContradiction fun n => no ⟨t, h, n⟩)
  refine ⟨[t], fun s hs => List.mem_singleton.mp hs ▸ ht, ?_⟩
  intro b le u hit
  exact False.elim (miss ((marked.mp hit).1.le (le (D.covers_point [t] t (.head _)))))

theorem excluded (no : ∀ a t, ¬ x.has (mark a v t)) : Shield p v x y :=
  ⟨[], (fun _ h => nomatch h), fun a _ t h => False.elim (no a t h)⟩

theorem join {x' y' : D} (l : Shield p v x y) (r : Shield p v x' y') :
    Shield p v (unionD x x') (unionD y y') := by
  obtain ⟨a, ha, keep⟩ := l
  obtain ⟨b, hb, hold⟩ := r
  refine ⟨a ++ b, ha.append hb, ?_⟩
  intro c le t hit
  exact Or.imp (keep c (le_trans (D.covers_point (a ++ b)).left.le le) t)
    (hold c (le_trans (D.covers_point (a ++ b)).right.le le) t) hit

theorem project (s : Shield p v x y) (le : select p f ≤ x) : f v ≤ y := by
  obtain ⟨a, ha, keep⟩ := s
  exact fun hit => keep a (le_refl _) _ (le (marked.mpr ⟨ha, hit⟩))

end Shield
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Palette
