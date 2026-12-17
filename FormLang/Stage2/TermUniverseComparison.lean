import FormLang.Stage2.TermUniverseStable
import FormLang.Stage2.TermSortedFactors

/-!
# From finite observations back to unrestricted dependent products

A comparison at probes is enough to determine the entire extension of
any *decoded* product comparable to a finite observation. No scalar
formation premise is required for its actual fibers. This discharges
sorted-factor compatibility for the join-saturated graph.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

open OrderedAlgebra SeparatedAlgebra

variable {a b c d x : D} {P : Prop} {X Z : D → Prop} {Y : D → D → Prop} {s : Simple}

namespace Stable

private theorem scalar_sections (dom : Stable a X) (fam : ∀ x, X x → Stable (app b x) (Y x))
    {Q : D → Prop} (p : Formula c P) (q : P → ∀ x, Formula (app d x) (Q x))
    (r : Near (pair a b) (pair c d)) :
    instanceD.sections X Y = fun _ => P → ∀ x, Q x := by
  obtain ⟨args, funs⟩ := pair_near r
  cases dom.reflects.formula p args
  have eq (x) (hp : P) := (fam x hp).reflects.formula (q hp x) (near_app instanceD funs x)
  exact funext fun _ => propext ⟨fun f hp x => (congrFun (eq x hp) _).mp (f x hp),
    fun f x hp => (congrFun (eq x hp) _).mpr (f hp x)⟩

private theorem simple_sections (dom : Stable a X) (fam : ∀ x, X x → Stable (app b x) (Y x))
    {Q : s.Value → Prop} (sh : Shape c s) (q : ∀ v, Formula (app d (s.probe v)) (Q v))
    (r : Near (pair a b) (pair c d)) :
    instanceD.sections X Y = fun _ => ∀ v, Q v := by
  obtain ⟨args, funs⟩ := pair_near r
  cases dom.reflects.shape sh args
  have pin (v : s.Value) := Simple.probe_has Formula.coherent v
  have eq (v) := (fam _ (pin v)).reflects.formula (q v) (near_app instanceD funs _)
  apply funext
  intro f
  apply propext
  constructor
  · exact fun ok v => (congrFun (eq v) _).mp (ok _ (pin v))
  · intro all x hx
    obtain ⟨v, same⟩ := fiber_probe fam hx
    exact (congrFun (same.trans (eq v)) _).mpr (all v)

private theorem high_sections (dom : Stable a X) (fam : ∀ x, X x → Stable (app b x) (Y x))
    {Q : D → Prop} {n : Nat} (q : ∀ x, Formula (app d x) (Q x))
    (r : Near (pair a b) (pair (instanceD.univ (n+1)) d)) :
    instanceD.sections X Y = fun _ => ∀ x, Q x := by
  obtain ⟨args, funs⟩ := pair_near r
  have eq (x) (hx : X x) := (fam x hx).reflects.formula (q x) (near_app instanceD funs x)
  have atBit := dom.sort_inhabited args
  have same (x y : D) : Q x = Q y := by
    have u := q (unionD x y)
    exact ((q x).agree u (.inl (mono_right d (into_union_left _ _)))).trans
      ((q y).agree u (.inl (mono_right d (into_union_right _ _)))).symm
  exact funext fun _ => propext ⟨
    fun ok x => (same _ x).mp ((congrFun (eq _ atBit) _).mp (ok _ atBit)),
    fun all x hx => (congrFun (eq x hx) _).mpr (all x)⟩

/-- The domain and fibers are verified before using observations of the
product. Neither is postulated for a general scalar code. -/
theorem product_reflects (dom : Stable a X) (fam : ∀ x, X x → Stable (app b x) (Y x)) :
    Reflects (pair a b) (instanceD.sections X Y) := by
  constructor
  · intro z P h r
    induction h with
    | atom => exact False.elim (bit_not_pair r.flip)
    | pi p q => exact scalar_sections dom fam p q r
    | quant sh q => exact simple_sections dom fam sh q r
    | high q => exact high_sections dom fam q r
    | join _ _ l k => exact (Prime.near (prime_pair _ _) r).elim l k
  · intro z t sh r
    cases sh with
    | prop => exact False.elim (pair_not_sort r)
    | @arr c d s t arg family =>
      obtain ⟨args, funs⟩ := pair_near r
      cases dom.reflects.shape arg args
      have eq (x) (hx : Simple.Has Formula s x) : Y x = Simple.Has Formula t := by
        obtain ⟨v, same⟩ := fiber_probe fam hx
        have hv := Simple.probe_has Formula.coherent v
        exact same.trans ((fam _ hv).reflects.shape (family v) (near_app instanceD funs _))
      exact funext fun _ => propext ⟨fun f x hx => eq x hx ▸ f x hx,
        fun f x hx => (eq x hx).symm ▸ f x hx⟩

/-- No stability assumption is left on the interpretation. -/
theorem of_decode (h : instanceD.Decode graph a X) : Stable a X := by
  induction h with
  | ground g => obtain ⟨_, p, rfl⟩ := g; exact .ground p
  | sort n => exact .sort n
  | pi _ _ _ dom fam => exact .pi dom fam (product_reflects dom fam)

end Stable

theorem near_extension (h : instanceD.Decode graph a X) (k : instanceD.Decode graph b Z)
    (r : Near a b) : X = Z :=
  (Stable.of_decode h).agree (.of_decode k) r

/-- The full sorted product rule applies even if the scalar constructor
obtained the same code by testing only representatives of its domain. -/
theorem factors : instanceD.Factors graph := by
  rintro a b Z X Y ⟨P, h, rfl⟩ dom fam
  have ok := Stable.product_reflects (Stable.of_decode dom)
    (fun x hx => Stable.of_decode (fam x hx))
  exact (ok.formula h (.inl (le_refl _))).symm

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
