import FormLang.Stage2.TermUniverseViews

/-!
# Reflection for products of signed domains

Only a view of the actual fibers is required. In particular the family
need not contain any extraneous tests used by a different, comparable
product. The latter's certificate already guarantees that all its tests
are true if its obligatory probes are true.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded.View

open OrderedAlgebra SeparatedAlgebra

variable {a b c d x : D} {X : D → Prop} {Y : D → D → Prop} {P : Prop} {p : Window} {i : Sign}

private theorem implication (link : Link a X) (fam : ∀ x, X x → View (app b x) (Y x))
    (obs : Signal c i) (out : i.holds → ∀ x, Scalar (app d x) P) (r : Near (pair a b) (pair c d)) :
    instanceD.sections X Y = fun _ => i.holds → P := by
  obtain ⟨args, funs⟩ := pair_near r
  obtain ⟨_, input, iff⟩ := link
  rw [input.agree obs args] at iff
  have eq (x) (hx : X x) := (fam x hx).reflects.scalar (out (iff.mpr ⟨x, hx⟩) x)
    (near_app instanceD funs x)
  apply funext
  intro f
  apply propext
  constructor
  · intro ok hp
    obtain ⟨z, hz⟩ := iff.mp hp
    exact (congrFun (eq _ hz) _).mp (ok z hz)
  · exact fun ok x hx => (congrFun (eq x hx) _).mpr (ok (iff.mpr ⟨x, hx⟩))

private theorem quantify (dom : View a X) (fam : ∀ x, X x → View (app b x) (Y x))
    {Q : D → Prop} (sh : Matches c p) (out : ∀ x, p.tests x → Scalar (app d x) (Q x))
    (sat : (∀ x, p.must x → Q x) → ∀ x, p.tests x → Q x) (r : Near (pair a b) (pair c d)) :
    instanceD.sections X Y = fun _ => ∀ x, p.must x → Q x := by
  obtain ⟨args, funs⟩ := pair_near r
  cases dom.reflects.window sh args
  have eq (x) (hx : p.typ x) (test : p.tests x) := (fam x hx).reflects.scalar (out x test)
    (near_app instanceD funs x)
  apply funext
  intro f
  apply propext
  constructor
  · exact fun ok x hx => (congrFun (eq x (Window.has hx) (Window.tested hx)) _).mp
      (ok x (Window.has hx))
  · intro all x hx
    obtain ⟨y, test, hy, same⟩ := tested_fiber fam hx
    exact (congrFun (same.trans (eq y hy test)) _).mpr (sat all y test)

private theorem scalar_view (dom : View a X) (link : Link a X)
    (fam : ∀ x, X x → View (app b x) (Y x)) (obs : Signal c i) (r : Near (pair a b) c)
    (e : i = .scalar P) : instanceD.sections X Y = fun _ => P := by
  induction obs with
  | atom => exact False.elim (bit_not_pair r.flip)
  | imp input out => cases e; exact implication link fam input out r
  | quant sh out sat => cases e; exact quantify dom fam sh out sat r
  | join _ _ ih ik => exact (Prime.near (prime_pair _ _) r).elim (fun q => ih q e) (fun q => ik q e)
  | point | sort | pi => cases e

theorem product (dom : View a X) (link : Link a X) (fam : ∀ x, X x → View (app b x) (Y x)) :
    View (pair a b) (instanceD.sections X Y) := by
  refine .maps dom fam ⟨fun obs r => scalar_view dom link fam obs r rfl, ?_⟩
  intro z t sh r
  cases sh with
  | high => exact False.elim (pair_not_sort r)
  | small sh =>
    cases sh with
    | prop => exact False.elim (pair_not_sort r)
    | @arr c d s t arg family =>
      obtain ⟨args, funs⟩ := pair_near r
      cases dom.reflects.window (.small arg) args
      have eq (x) (hx : (Window.small s).typ x) : Y x = Simple.Has Scalar t := by
        obtain ⟨_, ⟨v, rfl⟩, hv, same⟩ := tested_fiber fam hx
        exact same.trans ((fam _ hv).reflects.window (.small (family v)) (near_app instanceD funs _))
      exact funext fun _ => propext ⟨fun f x hx => eq x hx ▸ f x hx,
        fun f x hx => (eq x hx).symm ▸ f x hx⟩
  | @maps c d p q _ arg family =>
    obtain ⟨args, funs⟩ := pair_near r
    cases dom.reflects.window arg args
    have eq (x) (hx : p.typ x) := (fam x hx).reflects.window (family x (Window.possible hx))
      (near_app instanceD funs x)
    exact funext fun _ => propext ⟨fun f x hx => eq x hx ▸ f x hx,
      fun f x hx => (eq x hx).symm ▸ f x hx⟩

/-- A realizer inhabiting any view provides the common point. -/
theorem pointed (h : View a X) (hx : X x) : X (bit true) := by
  induction h generalizing x with
  | atom => exact hx
  | sort => exact point _
  | maps _ _ _ _ ih =>
    intro z hz
    rw [show instanceD.app (bit true) z = bit true from app_tag 1 z]
    exact ih z hz (hx z hz)

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Guarded.View
