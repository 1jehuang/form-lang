import Init

/-!
# Finite observations with labels and simultaneous demands

This is the finite-input construction of `TermAlgebraDomain`, with a different
set of terminal observations: an arbitrary label carries a finite list of
slot/observation pairs. The observations in a list are themselves finite
trees. No enumeration of the labels, and no decidable equality, is needed.

Entailment is contravariant in input requirements. A terminal observation has
no input requirements and produces itself, so it too is visible by application.
-/
namespace FormLang.Stage2.TermKernel.TermOpenOrder

universe u

inductive Token (T : Type u) where
  | mark (i : T) (requests : List (Nat × Token T))
  | arr (args : List (Token T)) (result : Token T)

variable {T : Type u}

namespace Token

def args : Token T → List (Token T)
  | .mark _ _ => []
  | .arr a _ => a

def result : Token T → Token T
  | .mark i rs => .mark i rs
  | .arr _ b => b

def tip : Token T → Token T
  | .mark i rs => .mark i rs
  | .arr _ b => b.tip

inductive Entails : Token T → Token T → Prop where
  | refl {t} : Entails t t
  | trans {s t u} : Entails s t → Entails t u → Entails s u
  | nil {b c d} : Entails b d → Entails (.arr [] b) (.arr c d)
  | cons {a b c d x y} : y ∈ c → Entails y x → Entails (.arr a b) (.arr c d) →
      Entails (.arr (x :: a) b) (.arr c d)
  | expand {i rs} : Entails (.mark i rs) (.arr [] (.mark i rs))
  | fold {i rs} : Entails (.arr [] (.mark i rs)) (.mark i rs)

variable {s t : Token T}

theorem Entails.arr {a c : List (Token T)} (ha : ∀ x ∈ a, ∃ y ∈ c, Entails y x)
    (hb : Entails s t) : Entails (.arr a s) (.arr c t) := by
  induction a with
  | nil => exact .nil hb
  | cons x _ ih =>
    obtain ⟨y, hy, yx⟩ := ha x (.head _)
    exact .cons hy yx (ih fun z hz => ha z (.tail x hz))

theorem Entails.view (h : Entails s t) :
    (∀ x ∈ s.args, ∃ y ∈ t.args, Entails y x) ∧ Entails s.result t.result ∧ s.tip = t.tip := by
  induction h with
  | refl | expand | fold => exact ⟨fun x hx => ⟨x, hx, .refl⟩, .refl, rfl⟩
  | trans _ _ ih ik =>
    refine ⟨?_, ih.2.1.trans ik.2.1, ih.2.2.trans ik.2.2⟩
    intro x hx
    obtain ⟨y, hy, yx⟩ := ih.1 x hx
    obtain ⟨z, hz, zy⟩ := ik.1 y hy
    exact ⟨z, hz, zy.trans yx⟩
  | nil r ih => exact ⟨(fun _ hx => nomatch hx), r, ih.2.2⟩
  | cons hy yx _ _ ih =>
    refine ⟨?_, ih.2⟩
    intro z hz
    cases hz with
    | head => exact ⟨_, hy, yx⟩
    | tail _ h => exact ih.1 z h

end Token

/-- A realizer contains every observation implied by one of its observations. -/
structure D (T : Type u) where
  has : Token T → Prop
  closed : ∀ {s t}, Token.Entails s t → has s → has t

namespace D

instance : LE (D T) := ⟨fun x y => ∀ {t}, x.has t → y.has t⟩

variable {x y : D T} {a b : List (Token T)}

theorem ext (h : ∀ t, x.has t ↔ y.has t) : x = y := by
  cases x; cases y
  congr
  exact funext fun t => propext (h t)

def Covers (x : D T) (a : List (Token T)) : Prop := ∀ t ∈ a, x.has t

theorem Covers.mono (h : x.Covers a) (xy : x ≤ y) : y.Covers a := fun t ht => xy (h t ht)

theorem Covers.append (ha : x.Covers a) (hb : x.Covers b) : x.Covers (a ++ b) :=
  fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t)

theorem Covers.left (h : x.Covers (a ++ b)) : x.Covers a :=
  fun t ht => h t (List.mem_append.mpr (.inl ht))

theorem Covers.right (h : x.Covers (a ++ b)) : x.Covers b :=
  fun t ht => h t (List.mem_append.mpr (.inr ht))

def point (a : List (Token T)) : D T where
  has t := ∃ s ∈ a, Token.Entails s t
  closed h hs := by
    obtain ⟨u, hu, us⟩ := hs
    exact ⟨u, hu, us.trans h⟩

theorem covers_point (a : List (Token T)) : (point a).Covers a := fun t ht => ⟨t, ht, .refl⟩

theorem Covers.le (h : x.Covers a) : point a ≤ x := by
  intro t ht
  obtain ⟨s, hs, st⟩ := ht
  exact x.closed st (h s hs)

end D

def app (f x : D T) : D T where
  has t := ∃ a, f.has (.arr a t) ∧ x.Covers a
  closed h hs := by
    obtain ⟨a, ha, hx⟩ := hs
    exact ⟨a, f.closed (.arr (fun t ht => ⟨t, ht, .refl⟩) h) ha, hx⟩

theorem app_mono {f g x y : D T} (fg : f ≤ g) (xy : x ≤ y) : app f x ≤ app g y :=
  fun ⟨a, ha, hx⟩ => ⟨a, fg ha, hx.mono xy⟩

def join (x y : D T) : D T where
  has t := x.has t ∨ y.has t
  closed h p := p.imp (x.closed h) (y.closed h)

theorem app_join (f g x : D T) : app (join f g) x = join (app f x) (app g x) := by
  apply D.ext
  intro t
  constructor
  · rintro ⟨a, h, ha⟩
    exact h.imp (fun hf => ⟨a, hf, ha⟩) (fun hg => ⟨a, hg, ha⟩)
  · rintro (⟨a, hf, ha⟩ | ⟨a, hg, ha⟩)
    · exact ⟨a, .inl hf, ha⟩
    · exact ⟨a, .inr hg, ha⟩

private theorem app_point (f : D T) (a : List (Token T)) (t : Token T) :
    (app f (.point a)).has t ↔ f.has (.arr a t) := by
  constructor
  · rintro ⟨b, hb, ha⟩
    exact f.closed (.arr ha .refl) hb
  · exact fun ht => ⟨a, ht, D.covers_point a⟩

theorem extensional {f g : D T} (h : ∀ x, app f x = app g x) : f = g := by
  have e (a : List (Token T)) (b : Token T) : f.has (.arr a b) ↔ g.has (.arr a b) := by
    rw [← app_point, ← app_point, h]
  apply D.ext
  intro t
  cases t with
  | mark i rs =>
    have ht := e [] (.mark i rs)
    exact ⟨fun hf => g.closed .fold (ht.mp (f.closed .expand hf)),
      fun hg => f.closed .fold (ht.mpr (g.closed .expand hg))⟩
  | arr a b => exact e a b

/-- A true test has a finite set of sufficient input observations. -/
def Supported (P : D T → Prop) : Prop :=
  ∀ x, P x → ∃ a, x.Covers a ∧ ∀ y, y.Covers a → P y

/-- Combine finitely many input tests. Used both in application and in the
simultaneous slot requirements carried by a mark. -/
theorem supported_all {I : Type u} {P : I → D T → Prop} (h : ∀ i, Supported (P i))
    (is : List I) : Supported (fun x => ∀ i ∈ is, P i x) := by
  intro x hx
  induction is with
  | nil => exact ⟨[], (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  | cons i is ih =>
    obtain ⟨a, ha, hi⟩ := h i x (hx i (.head _))
    obtain ⟨b, hb, hs⟩ := ih (fun j hj => hx j (.tail i hj))
    refine ⟨a ++ b, ha.append hb, ?_⟩
    intro y hy j hj
    cases hj with
    | head => exact hi y hy.left
    | tail _ h => exact hs y hy.right j h

def Continuous (F : D T → D T) : Prop := ∀ t, Supported (fun x => (F x).has t)

def lam (F : D T → D T) : D T where
  has t := ∃ a, (D.point t.args).Covers a ∧ (F (.point a)).has t.result
  closed h hs := by
    obtain ⟨a, ha, hout⟩ := hs
    have inc : (D.point _).Covers _ := h.view.1
    exact ⟨a, ha.mono inc.le, (F (.point a)).closed h.view.2.1 hout⟩

namespace Continuous

variable {F G : D T → D T}

theorem mono (h : Continuous F) {x y : D T} (xy : x ≤ y) : F x ≤ F y := by
  intro t ht
  obtain ⟨a, ha, force⟩ := h t x ht
  exact force y (ha.mono xy)

theorem id : Continuous (fun x : D T => x) := by
  intro t x ht
  refine ⟨[t], ?_, fun y hy => hy t (.head _)⟩
  intro s hs
  cases List.mem_singleton.mp hs
  exact ht

theorem const (c : D T) : Continuous (fun _ => c) :=
  fun _ _ ht => ⟨[], (fun _ h => nomatch h), fun _ _ => ht⟩

theorem app (hf : Continuous F) (hg : Continuous G) :
    Continuous (fun x => app (F x) (G x)) := by
  rintro t x ⟨a, ha, hx⟩
  obtain ⟨b, hb, hfun⟩ := hf (.arr a t) x ha
  obtain ⟨c, hc, harg⟩ := supported_all hg a x hx
  exact ⟨b ++ c, hb.append hc, fun y hy => ⟨a, hfun y hy.left, harg y hy.right⟩⟩

theorem lam {B : D T → D T → D T} (h : ∀ y, Continuous (fun x => B x y)) :
    Continuous (fun x => lam (B x)) := by
  rintro t x ⟨a, ha, hout⟩
  obtain ⟨b, hb, force⟩ := h (.point a) t.result x hout
  exact ⟨b, hb, fun y hy => ⟨a, ha, force y hy⟩⟩

end Continuous

private theorem app_lam {F : D T → D T} (h : Continuous F) (x : D T) : app (lam F) x = F x := by
  apply D.ext
  intro t
  constructor
  · rintro ⟨a, ⟨b, hb, hout⟩, ha⟩
    exact h.mono (hb.mono ha.le).le hout
  · intro ht
    obtain ⟨a, ha, force⟩ := h t x ht
    exact ⟨a, ⟨a, D.covers_point a, force _ (D.covers_point a)⟩, ha⟩

def K : D T := lam fun x => lam fun _ => x

def S : D T := lam fun f => lam fun g => lam fun x => app (app f x) (app g x)

theorem appK (x y : D T) : app (app K x) y = x := by
  unfold K
  rw [app_lam, app_lam]
  · exact .const x
  · exact .lam fun _ => .id

theorem appS (f g x : D T) : app (app (app S f) g) x = app (app f x) (app g x) := by
  unfold S
  rw [app_lam, app_lam, app_lam]
  · exact .app (.app (.const f) .id) (.app (.const g) .id)
  · exact .lam fun y => .app (.const (app f y)) (.app .id (.const y))
  · exact .lam fun h => .lam fun y => .app (.app .id (.const y)) (.const (app h y))

end FormLang.Stage2.TermKernel.TermOpenOrder
