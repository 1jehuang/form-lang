import FormLang.Stage2.TermUniverseForm
import FormLang.Stage2.TermUniverseShape

/-!
# Independent names for the first positive universe

These names are built *before* the inductive code graph. A constructor
for a dependent product takes one syntactic name per finite observation
class. Names are not obtained by inspecting the truth of arbitrary
propositions. The separate `Small` judgment can quantify over these
names without a negative occurrence of its own extension.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent

open Palette OrderedAlgebra

/-- The same ordered algebra, with odd colors reserved for sorts. -/
def U (n : Nat) := tag (2*n + 3)

variable (A : Test) (f : A.V → D)

def route : List A.V → D → D
  | [], _ => K
  | v :: vs, x => select (A.check v x) fun c => if c then f v else route vs x

theorem route_cont (vs : List A.V) : Continuous (route A f vs) := by
  induction vs with
  | nil => exact .const _
  | cons i vs ih =>
    refine continuous_select (A.check_cont i .id) (F := fun v x =>
      if v then f i else route A f vs x) ?_
    intro v
    cases v
    · exact ih
    · exact .const _

def dispatch := lam (route A f A.stock.values)

/-- Syntactic products are made out of already named types and families
of already named fibers. This judgment mentions no scalar graph. -/
inductive Name : D → Form → Prop where
  | atom (v : Bool) : Name (bit v) (scalar (v = true))
  | prop : Name (U 0) (some Test.prop)
  | pi {a : D} {T : Test} {b : T.V → D} {B : T.V → Form} : Name a (some T) →
      (∀ i, Name (b i) (B i)) → Name (pair a (dispatch T b)) (formPi T B)

def Named (x : D) := ∃ X, Name x X

/-- `over` is self-quantification over first-universe codes, using the
syntactic names only. `branch` and `join` apply to arbitrary small types,
not merely to the two scalar labels. -/
inductive Small : D → Form → Prop where
  | atom (v : Bool) : Small (bit v) (scalar (v = true))
  | prop : Small (U 0) (some Test.prop)
  | void {a b} : Small a none → Small (pair a b) (some Test.full)
  | pi {a b} {T : Test} {B : T.V → Form} : Small a (some T) →
      (∀ i, Small (app b (T.probe i)) (B i)) → Small (pair a b) (formPi T B)
  | over {b} {Q : D → Prop} : (∀ z, Named z → Small (app b z) (scalar (Q z))) →
      Small (pair (U 1) b) (scalar (∀ z, Named z → Q z))
  | branch {p v f X} : Small p (scalar (v = true)) → Small (f v) X → Small (select p f) X
  | join {x y X} : Small x X → Small y X → Small (unionD x y) X

variable {A f} {x y p : D} {X Y : Form} {v : Bool} {n : Nat} {t : Token}

namespace Small

theorem hit (h : Small x X) : ∃ t, x.has t := by
  induction h with
  | atom v => exact ⟨.atom v.toNat, rfl⟩
  | prop => exact ⟨.atom 3, rfl⟩
  | void | pi | over => exact pair_hit _ _
  | @branch p v _ _ _ _ _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨mark [] v t, marked.mpr ⟨(fun _ h => nomatch h), ht⟩⟩
  | join _ _ ih _ => obtain ⟨t, ht⟩ := ih; exact ⟨t, .inl ht⟩

theorem not_high_color (h : Small x X) (hx : x.has t) (i : Nat) : t.color ≠ 2*(i+1)+3 := by
  induction h with
  | atom v => have e : t.color = v.toNat := hx; have := bit_low v; omega
  | prop => have e : t.color = 3 := hx; omega
  | void | pi | over => rw [pair_color hx]; omega
  | branch => exact selected_even hx _
  | join _ _ ih ik => exact Or.elim hx ih ik

theorem not_high (h : Small x X) : ¬ Near x (U (n+1)) := by
  rintro (le | le)
  · obtain ⟨_, ht⟩ := h.hit
    exact h.not_high_color ht n (le ht)
  · exact h.not_high_color (le (t := .atom (2*(n+1)+3)) rfl) n rfl

/-- For every tested side, only upper selectors whose conditions extend
that side's condition matter. The remaining ones can be blocked with a
single finite input demand. -/
theorem shield (k : Small y Y)
    (same : ∀ {q w}, Small q (scalar (w = true)) → p ≤ q → v = w) :
    ∃ z, Small z Y ∧ Shield p v y z := by
  induction k with
  | atom w =>
    refine ⟨_, .atom w, .excluded ?_⟩
    intro a t ht
    have e : (mark a v t).color = w.toNat := ht
    rw [mark_color] at e
    have := bit_low w
    have := paint_high a v t.color
    omega
  | prop =>
    refine ⟨_, .prop, .excluded ?_⟩
    exact fun a t ht => paint_odd _ _ _ 0 ((mark_color a v t).symm.trans ht)
  | void dom => exact ⟨_, .void (b := K) dom, .excluded not_marked⟩
  | pi dom fam => exact ⟨_, .pi dom fam, .excluded not_marked⟩
  | over fam => exact ⟨_, .over fam, .excluded not_marked⟩
  | @branch q w g _ cond arm =>
    by_cases le : p ≤ q
    · cases same cond le
      exact ⟨_, arm, .direct ..⟩
    · exact ⟨_, .branch cond arm, .incompatible le⟩
  | join _ _ ih ik =>
    obtain ⟨_, l, a⟩ := ih
    obtain ⟨_, r, b⟩ := ik
    exact ⟨_, .join l r, a.join b⟩
where
  not_marked {a b : D} (l : List Token) (t : Token) : ¬ (pair a b).has (mark l v t) := by
    intro h
    have e := pair_color h
    rw [mark_color] at e
    exact Nat.ne_of_gt (paint_high ..) e

end Small
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent
