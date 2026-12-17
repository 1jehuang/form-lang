import FormLang.Stage2.TermUniverseSelector
import FormLang.Stage2.TermUniverseSimple

/-!
# Finite presentations with dependent result types

The table is fixed before any graph of scalar codes is supplied. Its
logical relation is interpreted only later. In particular the type of
values, their probes and the representation of a decision tree do not
mention any semantic truth test. `Flexible.choose` only asks for scalar
information on the selected side, unlike the older two-sided branch law.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent

open OrderedAlgebra Palette

structure Flexible (L : Scalars) : Prop extends Coherent L where
  choose : ∀ {p v} {f : Bool → D} {P}, L p (v = true) → L (f v) P → L (select p f) P

/-- Enumerate dependent tuples, with no common codomain or enumeration
order required of the fibers. -/
private theorem tuples {V : Type} {W : V → Type} (s : ∀ i, Stock (W i)) (xs : List V) :
    ∃ fs : List ((i : V) → W i), ∀ f : (i : V) → W i, ∃ g ∈ fs, ∀ x ∈ xs, g x = f x := by
  classical
  induction xs with
  | nil => exact ⟨[fun i => (s i).first], fun _ => ⟨_, .head _, fun _ h => nomatch h⟩⟩
  | cons x xs ih =>
    obtain ⟨fs, yes⟩ := ih
    let set (g : (i : V) → W i) (v : W x) (i : V) : W i := if h : x = i then h ▸ v else g i
    refine ⟨fs.flatMap fun g => (s x).values.map (set g), ?_⟩
    intro f
    obtain ⟨g, hg, eq⟩ := yes f
    refine ⟨set g (f x), List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨_, (s x).covers _, rfl⟩⟩, ?_⟩
    intro i hi
    unfold set
    split
    · subst i; rfl
    · rename_i ne
      exact eq i ((List.mem_cons.mp hi).resolve_left (Ne.symm ne))

noncomputable def depStock {V : Type} {W : V → Type} (a : Stock V) (b : ∀ i, Stock (W i)) :
    Stock ((i : V) → W i) where
  values := Classical.choose (tuples b a.values)
  covers f := by
    obtain ⟨g, hg, yes⟩ := Classical.choose_spec (tuples b a.values) f
    have eq : g = f := funext fun i => yes i (a.covers i)
    exact eq ▸ hg
  first i := (b i).first

structure Test where
  V : Type
  stock : Stock V
  probe : V → D
  check : V → D → D
  check_cont : ∀ v {g : D → D}, Continuous g → Continuous (fun x => check v (g x))
  index : Scalars → D → V → Prop

namespace Test

variable {L : Scalars} {A : Test}

def has (A : Test) (L : Scalars) (x : D) := ∃ v, A.index L x v

structure Sound (A : Test) (L : Scalars) : Prop where
  probe : ∀ v, A.index L (A.probe v) v
  check : ∀ {x v}, A.index L x v → ∀ w, L (A.check w x) (v = w)
  agree : ∀ {x y v w}, A.index L x v → A.index L y w → Near x y → v = w
  join : ∀ {x y v}, A.index L x v → A.index L y v → A.index L (unionD x y) v
  choose : ∀ {p v} {f : Bool → D} {i}, L p (v = true) → A.index L (f v) i → A.index L (select p f) i

/-- One observation class for all realizers. -/
def full : Test where
  V := Unit
  stock := ⟨[()], by simp, ()⟩
  probe _ := K
  check _ _ := bit true
  check_cont := fun _ {_} _ => .const _
  index _ _ _ := True

/-- The two truth values, not just the two distinguished codes. -/
def prop : Test where
  V := Bool
  stock := Table.bool.stock
  probe := bit
  check := Table.bool.check
  check_cont := Table.bool.check_cont
  index L x v := L x (v = true)

theorem full_sound (h : Flexible L) : full.Sound L := by
  constructor
  · exact fun _ => trivial
  · intro _ v _ w
    have e : v = w := @Subsingleton.elim Unit _ v w
    exact (show (true = true) = (v = w) from propext ⟨fun _ => e, fun _ => rfl⟩) ▸ h.atom true
  · exact fun _ _ _ => @Subsingleton.elim Unit _ _ _
  · exact fun _ _ => trivial
  · exact fun _ _ => trivial

theorem prop_sound (h : Flexible L) : prop.Sound L where
  probe := h.atom
  check := (Table.bool_sound h.toLogic).test
  agree := fun l r q => Bool.eq_iff_iff.mpr (Iff.of_eq (h.agree l r q))
  join := h.union
  choose := h.choose

variable (A : Test) (B : A.V → Test)

abbrev Tuple := (i : A.V) → (B i).V

def pick (f : A.Tuple B) : List A.V → D → D
  | [], _ => K
  | i :: is, x => select (A.check i x) fun v => if v then (B i).probe (f i) else pick f is x

theorem pick_cont (f : A.Tuple B) (is : List A.V) : Continuous (A.pick B f is) := by
  induction is with
  | nil => exact .const _
  | cons i _ ih =>
    refine continuous_select (A.check_cont i .id) (F := fun v x =>
      if v then (B i).probe (f i) else A.pick B f _ x) ?_
    intro v
    cases v
    · exact ih
    · exact .const _

def inspect (f : A.Tuple B) : List A.V → D → D
  | [], _ => bit true
  | i :: is, x => both ((B i).check (f i) (app x (A.probe i))) (inspect f is x)

theorem inspect_cont (f : A.Tuple B) (is : List A.V) {g : D → D} (hg : Continuous g) :
    Continuous fun t => A.inspect B f is (g t) := by
  induction is with
  | nil => exact .const _
  | cons i _ ih => exact cont_both ((B i).check_cont (f i) (.app hg (.const _))) ih

noncomputable def pi : Test where
  V := A.Tuple B
  stock := depStock A.stock (fun i => (B i).stock)
  probe f := lam (A.pick B f A.stock.values)
  check f := A.inspect B f A.stock.values
  check_cont f := A.inspect_cont B f _
  index L x f := ∀ y i, A.index L y i → (B i).index L (app x y) (f i)

end Test
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent
