import FormLang.Stage2.TermUniverseTables

/-!
# Function spaces of finite observations

A finite extensional map is represented by a realizer of nested symbolic
branches. Testing an arbitrary realizer against that map takes a finite
conjunction of observations. Soundness is proved on *all* arguments of
the input relation, not just the entries of the table.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables

variable {V W : Type}

def Maps (E : D → V → Prop) (F : D → W → Prop) (f : D) (g : V → W) : Prop :=
  ∀ x v, E x v → F (app f x) (g v)

namespace Table

variable (A : Table V) (B : Table W)

def pick (f : V → W) : List V → D → D
  | [], _ => B.encode B.stock.first
  | v :: vs, x => B.branch (A.check v x) (B.encode (f v)) (pick f vs x)

theorem pick_cont (f : V → W) (vs : List V) : Continuous (pick A B f vs) := by
  induction vs with
  | nil => exact .const _
  | cons v _ ih => exact B.branch_cont (A.check_cont v .id) (.const _) ih

def examine (f : V → W) : List V → D → D
  | [], _ => bit true
  | v :: vs, x => both (B.check (f v) (app x (A.encode v))) (examine f vs x)

theorem examine_cont (f : V → W) (vs : List V) {g : D → D} (hg : Continuous g) :
    Continuous fun t => examine A B f vs (g t) := by
  induction vs with
  | nil => exact .const _
  | cons v _ ih => exact cont_both (B.check_cont (f v) (.app hg (.const _))) ih

def splitAt (p x y z : D) := B.branch p (app x z) (app y z)

theorem split_cont (p x y : D) : Continuous (splitAt B p x y) :=
  B.branch_cont (.const _) (.app (.const _) .id) (.app (.const _) .id)

noncomputable def arrow : Table (V → W) where
  stock := A.stock.arrow B.stock
  encode f := lam (pick A B f A.stock.values)
  check f := examine A B f A.stock.values
  branch p x y := lam (splitAt B p x y)
  check_cont := fun f => examine_cont A B f _
  branch_cont := fun hc hf hg => .lam fun _ =>
    B.branch_cont hc (.app hf (.const _)) (.app hg (.const _))

variable {A B} {L : Scalars} {E : D → V → Prop} {F : D → W → Prop}

namespace Sound

variable (ha : A.Sound L E) (hb : B.Sound L F)
include ha hb

theorem picks (f : V → W) (vs : List V) {x : D} {v : V} (hx : E x v) :
    ∃ w, F (pick A B f vs x) w ∧ (v ∈ vs → w = f v) := by
  induction vs with
  | nil => exact ⟨_, hb.encoded B.stock.first, fun h => nomatch h⟩
  | cons u us ih =>
    obtain ⟨w, hw, ok⟩ := ih
    have check := ha.test hx u
    by_cases e : v = u
    · exact ⟨_, hb.yes check (hb.encoded (f u)) hw e, fun _ => congrArg f e.symm⟩
    · exact ⟨_, hb.no check (hb.encoded (f u)) hw e,
        fun h => ok ((List.mem_cons.mp h).resolve_left e)⟩

theorem examines (h : Logic L) (g : V → W) (vs : List V) {x : D} {f : V → W}
    (hx : Maps E F x f) : L (examine A B g vs x) (∀ v ∈ vs, f v = g v) := by
  induction vs with
  | nil =>
    have eq : (true = true) = (∀ v ∈ ([] : List V), f v = g v) :=
      propext ⟨(fun _ _ hv => nomatch hv), fun _ => rfl⟩
    exact eq ▸ h.atom true
  | cons v vs ih =>
    have check := hb.test (hx _ v (ha.encoded v)) (g v)
    have eq : (f v = g v ∧ ∀ u ∈ vs, f u = g u) = (∀ u ∈ v :: vs, f u = g u) := by
      apply propext
      constructor
      · rintro ⟨hv, hs⟩ u hu
        cases hu with
        | head => exact hv
        | tail _ hu => exact hs u hu
      · exact fun q => ⟨q v (.head _), fun u hu => q u (.tail _ hu)⟩
    exact eq ▸ h.conjoins check ih

/-- Full function-space closure. In particular no code that decides an
arbitrary input's semantic truth has been introduced. -/
theorem arrow (h : Logic L) : (A.arrow B).Sound L (Maps E F) where
  encoded := by
    intro f x v hx
    change F (app (lam (pick A B f A.stock.values)) x) _
    rw [app_lam (pick_cont A B f A.stock.values)]
    obtain ⟨w, hw, ok⟩ := picks ha hb f A.stock.values hx
    exact ok (A.stock.covers v) ▸ hw
  test := by
    intro x f hx g
    have eq : (∀ v ∈ A.stock.values, f v = g v) = (f = g) :=
      propext ⟨fun ok => funext fun v => ok v (A.stock.covers v), fun e _ _ => by rw [e]⟩
    exact eq ▸ examines ha hb h g A.stock.values hx
  yes := by
    intro p P x f y g hp hx hy pos z v hz
    change F (app (lam (splitAt B p x y)) z) _
    rw [app_lam (split_cont B p x y)]
    exact hb.yes hp (hx z v hz) (hy z v hz) pos
  no := by
    intro p P x f y g hp hx hy negP z v hz
    change F (app (lam (splitAt B p x y)) z) _
    rw [app_lam (split_cont B p x y)]
    exact hb.no hp (hx z v hz) (hy z v hz) negP

end Sound
end Table
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables
