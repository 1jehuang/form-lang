import Init

/-!
# A set-size boundary for semantic tables

`Sizes` has no combinators, realization judgments, truth predicates,
typing or object-language quantifiers. It records a hierarchy of sizes
of sets of labels. In particular the set of labels of one level fits at
the next, and small indexed sums and power sets stay small. One may read
it as an explicit Grothendieck-universe hypothesis. No such hierarchy is
postulated here. All results using one must take it as an argument.

This module derives the coding and extensionality of arbitrary tables,
including tables with varying ranges, just from that size boundary.
-/
namespace FormLang.Stage2.TermKernel

universe u

structure Sizes (V : Type u) where
  low : Nat → V → Prop
  small : Nat → (V → Prop) → Prop
  tag : Nat → V
  pair : V → V → V
  pack : (V → Prop) → V
  tag_inj : ∀ {i j}, tag i = tag j → i = j
  pair_inj : ∀ {x y z w}, pair x y = pair z w → x = z ∧ y = w
  pair_ne_tag : ∀ x y i, pair x y ≠ tag i
  pack_inj : ∀ {i j X Y}, small i X → small j Y → pack X = pack Y → X = Y
  low_tag : ∀ i n, low i (tag n)
  low_pair : ∀ {i x y}, low i x → low i y → low i (pair x y)
  low_pack : ∀ {i X}, small i X → low i (pack X)
  low_raise : ∀ {i x}, low i x → low (i+1) x
  small_raise : ∀ {i X}, small i X → small (i+1) X
  small_low : ∀ {i X x}, small i X → X x → low i x
  small_levels : ∀ i, small (i+1) (low i)
  small_single : ∀ {i x}, low i x → small i (fun y => y = x)
  small_sub : ∀ {i X Y}, small i X → (∀ x, Y x → X x) → small i Y
  small_sum : ∀ {i X} {Y : V → V → Prop}, small i X → (∀ x, X x → small i (Y x)) →
    small i (fun z => ∃ x y, X x ∧ Y x y ∧ z = pair x y)
  small_power : ∀ {i X}, small i X → small i (fun z => ∃ Y : V → Prop,
    (∀ x, Y x → X x) ∧ z = pack Y)

namespace Sizes

variable {V : Type u} (H : Sizes V)

/-- A shape label and the set of its semantic values. -/
def object (label : V) (X : V → Prop) := H.pair label (H.pack X)

noncomputable def elems (a : V) : V → Prop := by
  classical
  exact if h : ∃ X, (∃ i, H.small i X) ∧ ∃ l, a = H.object l X then
    Classical.choose h else fun _ => False

/-- The graph of a function, restricted to its domain. -/
def table (X : V → Prop) (f : V → V) := H.pack (fun z => ∃ x, X x ∧ z = H.pair x (f x))

noncomputable def get (a x : V) : V := by
  classical
  exact if h : ∃ y, ∃ X : V → Prop, (∃ i, H.small i X) ∧ a = H.pack X ∧ X (H.pair x y)
    then Classical.choose h else H.tag 0

noncomputable def maps (a : V) (b : V → V) (z : V) :=
  ∃ f : V → V, (∀ x, H.elems a x → H.elems (b x) (f x)) ∧ z = H.table (H.elems a) f

variable {H} {i : Nat} {X : V → Prop} {l x a z : V} {f g b : V → V}

theorem elems_object (h : H.small i X) : H.elems (H.object l X) = X := by
  unfold elems
  split
  · rename_i ok
    obtain ⟨⟨_, small⟩, _, eq⟩ := Classical.choose_spec ok
    exact H.pack_inj small h (H.pair_inj eq).2.symm
  · rename_i no
    exact False.elim (no ⟨_, ⟨_, h⟩, _, rfl⟩)

theorem small_graph (d : H.small i X) (k : ∀ x, X x → H.low i (f x)) :
    H.small i (fun z => ∃ x, X x ∧ z = H.pair x (f x)) := by
  apply H.small_sub (H.small_sum (Y := fun x y => y = f x) d (fun x hx => H.small_single (k x hx)))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, _, hx, rfl, rfl⟩

theorem low_table (d : H.small i X) (k : ∀ x, X x → H.low i (f x)) :
    H.low i (H.table X f) := H.low_pack (small_graph d k)

theorem get_table (d : H.small i X) (k : ∀ x, X x → H.low i (f x)) (hx : X x) :
    H.get (H.table X f) x = f x := by
  unfold get
  split
  · rename_i ok
    obtain ⟨_, ⟨_, small⟩, eq, hit⟩ := Classical.choose_spec ok
    cases H.pack_inj (small_graph d k) small eq
    obtain ⟨y, _, pair⟩ := hit
    obtain ⟨rfl, e⟩ := H.pair_inj pair
    exact e
  · rename_i no
    exact False.elim (no ⟨_, _, ⟨_, small_graph d k⟩, rfl, x, hx, rfl⟩)

theorem table_congr (H : Sizes V) (eq : ∀ x, X x → f x = g x) : H.table X f = H.table X g := by
  apply congrArg H.pack
  funext z
  apply propext
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, by rw [← eq x hx]; exact e⟩,
    fun ⟨x, hx, e⟩ => ⟨x, hx, by rw [eq x hx]; exact e⟩⟩

/-- No choice of an encoding for a whole function space is needed. Its
members are subsets of the dependent sum. -/
theorem small_maps (d : H.small i (H.elems a))
    (k : ∀ x, H.elems a x → H.small i (H.elems (b x))) : H.small i (H.maps a b) := by
  apply H.small_sub (H.small_power (H.small_sum d k))
  rintro _ ⟨f, typed, rfl⟩
  refine ⟨_, ?_, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, _, hx, typed x hx, rfl⟩

end Sizes
end FormLang.Stage2.TermKernel
