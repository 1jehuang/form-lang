import FormLang.Stage2.TermAlgebraDomain

/-!
# Finite support, abstraction and the combinators

Each single output observation of a continuous operation is forced by
finitely many observations of its input. Such witnesses can be concatenated,
so application and abstraction preserve continuity in a parameter. This
suffices for iterated abstraction without postulating a reflexive domain.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra

namespace D

variable {x : D} {a b : List Token}

theorem Covers.append (ha : x.Covers a) (hb : x.Covers b) : x.Covers (a ++ b) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (ha t) (hb t)

theorem Covers.left (h : x.Covers (a ++ b)) : x.Covers a :=
  fun t ht => h t (List.mem_append.mpr (.inl ht))

theorem Covers.right (h : x.Covers (a ++ b)) : x.Covers b :=
  fun t ht => h t (List.mem_append.mpr (.inr ht))

end D

/-- Each output test has a finite sufficient input. -/
def Continuous (F : D → D) : Prop :=
  ∀ x t, (F x).has t → ∃ a, x.Covers a ∧ ∀ y, y.Covers a → (F y).has t

/-- Record outputs on finite inputs, then close the resulting observations
under entailment. The result is a realizer even before continuity is known. -/
def lam (F : D → D) : D where
  has t := ∃ a, (D.point t.args).Covers a ∧ (F (.point a)).has t.result
  closed h hs := by
    obtain ⟨a, ha, hout⟩ := hs
    have inc : (D.point _).Covers _ := h.view.1
    exact ⟨a, ha.mono inc.le, (F (.point a)).closed h.view.2 hout⟩

namespace Continuous

variable {F G : D → D}

theorem mono (h : Continuous F) {x y : D} (xy : x ≤ y) : F x ≤ F y := by
  intro t ht
  obtain ⟨a, ha, hforce⟩ := h x t ht
  exact hforce y (ha.mono xy)

theorem id : Continuous (fun x => x) := by
  intro x t ht
  refine ⟨[t], ?_, fun y hy => hy t (.head _)⟩
  intro s hs
  cases List.mem_singleton.mp hs
  exact ht

theorem const (c : D) : Continuous (fun _ => c) :=
  fun _ _ ht => ⟨[], (fun _ h => nomatch h), fun _ _ => ht⟩

/-- Combine finitely many finite supports. -/
theorem covers (h : Continuous F) (x : D) {a} (ha : (F x).Covers a) :
    ∃ b, x.Covers b ∧ ∀ y, y.Covers b → (F y).Covers a := by
  induction a with
  | nil => exact ⟨[], (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  | cons t ts ih =>
    obtain ⟨b, hb, ht⟩ := h x t (ha t (.head _))
    obtain ⟨c, hc, hts⟩ := ih (fun u hu => ha u (.tail t hu))
    refine ⟨b ++ c, hb.append hc, ?_⟩
    intro y hy u hu
    cases hu with
    | head => exact ht y hy.left
    | tail _ h => exact hts y hy.right u h

theorem app (hf : Continuous F) (hg : Continuous G) :
    Continuous (fun x => app (F x) (G x)) := by
  intro x t ht
  obtain ⟨a, ha, hx⟩ := ht
  obtain ⟨b, hb, hfun⟩ := hf x (.arr a t) ha
  obtain ⟨c, hc, harg⟩ := hg.covers x hx
  exact ⟨b ++ c, hb.append hc, fun y hy => ⟨a, hfun y hy.left, harg y hy.right⟩⟩

theorem lam {B : D → D → D} (h : ∀ y, Continuous (fun x => B x y)) :
    Continuous (fun x => lam (B x)) := by
  intro x t ht
  obtain ⟨a, ha, hout⟩ := ht
  obtain ⟨b, hb, hforce⟩ := h (.point a) x t.result hout
  exact ⟨b, hb, fun y hy => ⟨a, ha, hforce y hy⟩⟩

end Continuous

/-- On continuous functions, abstraction is a right inverse of application. -/
theorem app_lam {F : D → D} (h : Continuous F) (x : D) : app (lam F) x = F x := by
  apply D.ext
  intro t
  constructor
  · intro ht
    obtain ⟨a, ⟨b, hb, hout⟩, ha⟩ := ht
    exact h.mono (hb.mono ha.le).le hout
  · intro ht
    obtain ⟨a, ha, hforce⟩ := h x t ht
    exact ⟨a, ⟨a, D.covers_point a, hforce _ (D.covers_point a)⟩, ha⟩

/-- Conversely, every realizer represents a continuous function and is
recovered by abstracting that function. -/
theorem lam_app (f : D) : lam (app f) = f :=
  extensional (app_lam (.app (.const f) .id))

def K : D := lam fun x => lam fun _ => x

def S : D := lam fun f => lam fun g => lam fun x => app (app f x) (app g x)

theorem appK (x y : D) : app (app K x) y = x := by
  unfold K
  rw [app_lam, app_lam]
  · exact .const x
  · exact .lam fun _ => .id

theorem appS (f g x : D) : app (app (app S f) g) x = app (app f x) (app g x) := by
  unfold S
  rw [app_lam, app_lam, app_lam]
  · exact .app (.app (.const f) .id) (.app (.const g) .id)
  · exact .lam fun y => .app (.const (app f y)) (.app .id (.const y))
  · exact .lam fun h => .lam fun y => .app (.app .id (.const y)) (.const (app h y))

end FormLang.Stage2.TermKernel.TermAlgebra
