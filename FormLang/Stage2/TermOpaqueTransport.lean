import FormLang.Stage2.TermAlgebra

/-!
# Moving finite observations between palettes

A palette renames colors and may discard some input tests. A relation in
one direction only asks that observations of retained output colors survive.
It is preserved by application, K and S. We will use it twice: shift all
colors up one to reserve a fresh signal, then erase that signal and shift
back. In particular, emitting the signal cannot forge an old observation
of an SK polynomial, even if it uses the emitting variable internally.
-/
namespace FormLang.Stage2.TermKernel.TermOpaque

open TermAlgebra

structure Palette where
  paint : Nat → Nat
  keep : Nat → Bool

namespace Palette

mutual
  def token (p : Palette) : Token → Token
    | .atom n => .atom (p.paint n)
    | .arr a t => .arr (p.tests a) (p.token t)

  def tests (p : Palette) : List Token → List Token
    | [] => []
    | t :: a => if p.keep t.color then p.token t :: p.tests a else p.tests a
end

variable (p : Palette) {s t : Token} {a : List Token}

theorem color (t : Token) : (p.token t).color = p.paint t.color := by
  match t with
  | .atom _ => rfl
  | .arr _ u => exact color u

theorem mem (h : t ∈ a) (k : p.keep t.color) : p.token t ∈ p.tests a := by
  induction h with
  | head => simp only [tests, k, ↓reduceIte, List.mem_cons, true_or]
  | tail _ _ ih =>
    rw [tests]
    split
    · exact .tail _ ih
    · exact ih

theorem entails (h : Token.Entails s t) : Token.Entails (p.token s) (p.token t) := by
  induction h with
  | refl => exact .refl
  | trans _ _ ih ik => exact ih.trans ik
  | nil _ ih => exact .nil ih
  | cons hy yx _ ih ik =>
    rw [token, token, tests]
    split
    · rename_i k
      exact .cons (p.mem hy (yx.color_eq.symm ▸ k)) ih ik
    · exact ik
  | expand => exact .expand
  | fold => exact .fold

/-- Transfer every retained output test, recursively changing its finite inputs. -/
def Rel (x y : D) : Prop := ∀ t : Token, p.keep t.color → x.has t → y.has (p.token t)

variable {p} {x y f g : D}

theorem Rel.covers (h : p.Rel x y) (ha : x.Covers a) : y.Covers (p.tests a) := by
  induction a with
  | nil => exact fun _ ht => nomatch ht
  | cons t a ih =>
    have tail := ih (fun u hu => ha u (.tail t hu))
    rw [tests]
    split
    · rename_i k
      intro u hu
      cases hu with
      | head => exact h t k (ha t (.head _))
      | tail _ hu => exact tail u hu
    · exact tail

theorem point (p : Palette) (a : List Token) : p.Rel (.point a) (.point (p.tests a)) := by
  rintro t k ⟨s, hs, e⟩
  exact ⟨_, p.mem hs (e.color_eq.symm ▸ k), p.entails e⟩

theorem Rel.app (hf : p.Rel f g) (hx : p.Rel x y) : p.Rel (app f x) (app g y) := by
  rintro t k ⟨a, h, ha⟩
  exact ⟨p.tests a, hf (.arr a t) k h, hx.covers ha⟩

theorem Rel.abstract {F G : D → D} (hf : Continuous F) (hg : Continuous G)
    (body : ∀ {x y}, p.Rel x y → p.Rel (F x) (G y)) : p.Rel (lam F) (lam G) := by
  have arrow (a : List Token) (t : Token) (k : p.keep t.color) (h : (lam F).has (.arr a t)) :
      (lam G).has (.arr (p.tests a) (p.token t)) := by
    rw [← app_point, app_lam hf] at h
    rw [← app_point, app_lam hg]
    exact body (p.point a) t k h
  intro t k h
  cases t with
  | atom n => exact (lam G).closed .fold (arrow [] (.atom n) k ((lam F).closed .expand h))
  | arr a t => exact arrow a t k h

theorem relK (p : Palette) : p.Rel K K := by
  unfold K
  apply Rel.abstract (.lam fun _ => .id) (.lam fun _ => .id)
  intro x y h
  exact Rel.abstract (.const x) (.const y) fun _ => h

theorem relS (p : Palette) : p.Rel S S := by
  unfold S
  have outer : Continuous (fun f => lam fun g => lam fun x => app (app f x) (app g x)) :=
    .lam fun g => .lam fun x => .app (.app .id (.const x)) (.const (app g x))
  have middle (f : D) : Continuous (fun g => lam fun x => app (app f x) (app g x)) :=
    .lam fun x => .app (.const (app f x)) (.app .id (.const x))
  have inner (f g : D) : Continuous (fun x => app (app f x) (app g x)) :=
    .app (.app (.const f) .id) (.app (.const g) .id)
  exact Rel.abstract outer outer fun hf => Rel.abstract (middle _) (middle _) fun hg =>
    Rel.abstract (inner _ _) (inner _ _) fun hx => (hf.app hx).app (hg.app hx)

def shift : Palette := ⟨Nat.succ, fun _ => true⟩
def erase : Palette := ⟨Nat.pred, fun n => n != 0⟩

mutual
  theorem erase_token (t : Token) : erase.token (shift.token t) = t := by
    match t with
    | .atom _ => rfl
    | .arr a t => rw [token, token, erase_tests a, erase_token t]

  theorem erase_tests (a : List Token) : erase.tests (shift.tests a) = a := by
    match a with
    | [] => rfl
    | t :: a =>
      change erase.tests (shift.token t :: shift.tests a) = _
      rw [tests, color, ite_eq_left (show erase.keep (shift.paint t.color) = true from rfl),
        erase_token t, erase_tests a]
end

end Palette
end FormLang.Stage2.TermKernel.TermOpaque
