import Init

/-!
# A domain of finite observations for an extensional applicative algebra

An observation `arr a b` asks for output `b` given the finite input `a`.
More demanding inputs and weaker outputs weaken an observation. Each atom
is identified with the observation that it is produced on the empty input.
Thus *all* observations can be recovered by testing application, including
atoms. Distinct atoms still give distinct constant functions.

Only functions with finite witnesses for their output observations will be
represented. In particular this construction does not represent every set
function on the domain.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra

inductive Token where
  | atom (n : Nat)
  | arr (args : List Token) (result : Token)

namespace Token

def args : Token → List Token
  | .atom _ => []
  | .arr a _ => a

def result : Token → Token
  | .atom n => .atom n
  | .arr _ b => b

/-- Entailment of observations, contravariant in the finite input. -/
inductive Entails : Token → Token → Prop where
  | refl {t} : Entails t t
  | trans {s t u} : Entails s t → Entails t u → Entails s u
  | nil {b c d} : Entails b d → Entails (.arr [] b) (.arr c d)
  | cons {a b c d x y} : y ∈ c → Entails y x → Entails (.arr a b) (.arr c d) →
      Entails (.arr (x :: a) b) (.arr c d)
  | expand {n} : Entails (.atom n) (.arr [] (.atom n))
  | fold {n} : Entails (.arr [] (.atom n)) (.atom n)

variable {s t : Token}

theorem Entails.arr {a b c d} (ha : ∀ x ∈ a, ∃ y ∈ c, Entails y x) (hb : Entails b d) :
    Entails (.arr a b) (.arr c d) := by
  induction a with
  | nil => exact .nil hb
  | cons x xs ih =>
    obtain ⟨y, hy, yx⟩ := ha x (.head _)
    exact .cons hy yx (ih fun z hz => ha z (.tail x hz))

theorem Entails.view (h : Entails s t) :
    (∀ x ∈ s.args, ∃ y ∈ t.args, Entails y x) ∧ Entails s.result t.result := by
  induction h with
  | refl => exact ⟨fun x hx => ⟨x, hx, .refl⟩, .refl⟩
  | trans _ _ ih ik =>
    refine ⟨?_, ih.2.trans ik.2⟩
    intro x hx
    obtain ⟨y, hy, yx⟩ := ih.1 x hx
    obtain ⟨z, hz, zy⟩ := ik.1 y hy
    exact ⟨z, hz, zy.trans yx⟩
  | nil h => exact ⟨(fun _ hx => nomatch hx), h⟩
  | cons hy yx _ _ ih =>
    refine ⟨?_, ih.2⟩
    intro z hz
    cases hz with
    | head => exact ⟨_, hy, yx⟩
    | tail _ h => exact ih.1 z h
  | expand | fold => exact ⟨fun x hx => ⟨x, hx, .refl⟩, .refl⟩

def color : Token → Nat
  | .atom n => n
  | .arr _ b => color b

theorem Entails.color_eq (h : Entails s t) : s.color = t.color := by
  induction h with
  | refl | expand | fold => rfl
  | trans _ _ ih ik => exact ih.trans ik
  | nil _ ih => exact ih
  | cons _ _ _ _ ih => exact ih

end Token

/-- A realizer is an entailment-closed collection of observations. -/
structure D where
  has : Token → Prop
  closed : ∀ {s t}, Token.Entails s t → has s → has t

namespace D

instance : LE D := ⟨fun x y => ∀ {t}, x.has t → y.has t⟩

variable {x y : D} {a : List Token}

theorem ext (h : ∀ t, x.has t ↔ y.has t) : x = y := by
  cases x; cases y
  congr
  exact funext fun t => propext (h t)

theorem ext_arr (h : ∀ a b, x.has (.arr a b) ↔ y.has (.arr a b)) : x = y := by
  apply ext
  intro t
  cases t with
  | atom n =>
    have e := h [] (.atom n)
    exact ⟨fun hx => y.closed .fold (e.mp (x.closed .expand hx)),
      fun hy => x.closed .fold (e.mpr (y.closed .expand hy))⟩
  | arr a b => exact h a b

def Covers (x : D) (a : List Token) : Prop := ∀ t ∈ a, x.has t

theorem Covers.mono (h : x.Covers a) (xy : x ≤ y) : y.Covers a := fun t ht => xy (h t ht)

/-- The least realizer containing a given finite set of observations. -/
def point (a : List Token) : D where
  has t := ∃ s ∈ a, Token.Entails s t
  closed h hs := by
    obtain ⟨u, hu, us⟩ := hs
    exact ⟨u, hu, us.trans h⟩

theorem covers_point (a : List Token) : (point a).Covers a :=
  fun t ht => ⟨t, ht, .refl⟩

theorem Covers.le (h : x.Covers a) : point a ≤ x := by
  intro t ht
  obtain ⟨s, hs, st⟩ := ht
  exact x.closed st (h s hs)

end D

/-- Application tests all finite input requirements met by the argument. -/
def app (f x : D) : D where
  has t := ∃ a, f.has (.arr a t) ∧ x.Covers a
  closed h hs := by
    obtain ⟨a, ha, hx⟩ := hs
    exact ⟨a, f.closed (.arr (fun t ht => ⟨t, ht, .refl⟩) h) ha, hx⟩

theorem app_point (f : D) (a : List Token) (t : Token) :
    (app f (.point a)).has t ↔ f.has (.arr a t) := by
  constructor
  · intro h
    obtain ⟨b, hb, ha⟩ := h
    exact f.closed (.arr ha .refl) hb
  · exact fun ht => ⟨a, ht, D.covers_point a⟩

theorem extensional {f g : D} (h : ∀ x, app f x = app g x) : f = g := by
  apply D.ext_arr
  intro a b
  rw [← app_point, ← app_point, h]

end FormLang.Stage2.TermKernel.TermAlgebra
