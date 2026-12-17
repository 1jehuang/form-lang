import FormLang.Stage2.TermUniverseDiagonal
import FormLang.Stage2.TermUniverseProjection

/-!
# Forced exceptions to raw universe inversion

`Raw` allows arbitrary positive universes and arbitrary product domains
with an observable head separate from `Prop`. It inspects neither the
sort nor the extension of these domains. An interpretation on the ordered
algebra with an empty proposition has to leave that grammar, or it has
to accept a product over `Prop` whose family fails *at that very product*.
In particular, mere stratification of raw well-formed constructor trees
cannot produce a model, regardless of the height of the trees.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered

namespace Inversion

/-- Positive finite evidence that a code is not a pure product or that
its domain is visibly different from `Prop`. -/
def Off (n : Nat) (x : D) : Prop := ∃ t, x.has t ∧ t.color ≠ n

def Reject (x : D) : Prop := Off 2 x ∨ Off 3 (readLeft x)

def Accept (x : D) : Prop := (readLeft x).has (.atom 3)

/-- Neither the two tests nor their negations are assumed exhaustive on
arbitrary realizers. When both succeed both outputs are included. -/
def decode (e x : D) : D where
  has t := (Accept x ∧ (app (readRight x) x).has t) ∨ (Reject x ∧ e.has t)
  closed h p := p.imp (fun v => ⟨v.1, (app (readRight x) x).closed h v.2⟩)
    (fun v => ⟨v.1, e.closed h v.2⟩)

private theorem off_cont {n : Nat} {F : D → D} (h : Continuous F) {x : D} (off : Off n (F x)) :
    ∃ a, x.Covers a ∧ ∀ y, y.Covers a → Off n (F y) := by
  obtain ⟨t, ht, ne⟩ := off
  obtain ⟨a, ha, keep⟩ := h _ _ ht
  exact ⟨a, ha, fun y hy => ⟨t, keep y hy, ne⟩⟩

theorem decode_cont (e : D) : Continuous (decode e) := by
  intro x t h
  rcases h with ⟨yes, hit⟩ | ⟨no | no, hit⟩
  · obtain ⟨a, ha, keep⟩ := readLeft_cont x (.atom 3) yes
    obtain ⟨b, hb, hold⟩ := (Continuous.app readRight_cont .id) x t hit
    exact ⟨a ++ b, ha.append hb, fun y hy => .inl ⟨keep y hy.left, hold y hy.right⟩⟩
  · obtain ⟨a, ha, keep⟩ := off_cont .id no
    exact ⟨a, ha, fun y hy => .inr ⟨.inl (keep y hy), hit⟩⟩
  · obtain ⟨a, ha, keep⟩ := off_cont readLeft_cont no
    exact ⟨a, ha, fun y hy => .inr ⟨.inr (keep y hy), hit⟩⟩

theorem recover (e b : D) : decode e (pair (tag 3) b) = app b (pair (tag 3) b) := by
  have yes : Accept (pair (tag 3) b) := by rw [Accept, readLeft_pair]; rfl
  have no : ¬ Reject (pair (tag 3) b) := by
    rw [Reject, readLeft_pair]
    rintro (⟨_, hit, ne⟩ | ⟨_, hit, ne⟩)
    · exact ne (pair_color hit)
    · exact ne hit
  apply D.ext
  intro t
  change (Accept _ ∧ (app (readRight _) _).has t) ∨ (Reject _ ∧ e.has t) ↔ _
  rw [readRight_pair]
  exact ⟨fun h => (h.resolve_right (fun r => no r.1)).2, fun h => .inl ⟨yes, h⟩⟩

variable {e p a : D} {n : Nat}

theorem fallback (no : ¬ Accept p) (yes : Reject p) : decode e p = e := by
  apply D.ext
  intro t
  exact ⟨fun h => (h.resolve_left (fun r => no r.1)).2, fun h => .inr ⟨yes, h⟩⟩

/-- This includes all other universe tags, both bits and arbitrary raw
product codes. No restriction on either component of such a code. -/
def Other (a : D) : Prop := ¬ a.has (.atom 3) ∧ Off 3 a

theorem other_tag (ne : n ≠ 3) : Other (tag n) :=
  ⟨Ne.symm ne, .intro (.atom n) ⟨rfl, ne⟩⟩

theorem other_pair (a b : D) : Other (pair a b) := by
  obtain ⟨t, ht⟩ := pair_hit a b
  exact ⟨fun h => Nat.succ_ne_self 2 (pair_color h), t, ht,
    fun eq => Nat.succ_ne_self 2 (eq.symm.trans (pair_color ht))⟩

inductive Raw : D → Prop where
  | atom (i : Nat) : i ≠ 2 → Raw (tag i)
  | all (b : D) : Raw (pair (tag 3) b)
  | pi (a b : D) : Other a → Raw (pair a b)

theorem exception (raw : Raw p) (bad : decode e p ≠ e) :
    ∃ b, p = pair (tag 3) b ∧ decode e p = app b p := by
  cases raw with
  | atom i ne => exact False.elim (bad (fallback (readLeft_tag ne (.atom 3))
      (.inl ⟨.atom i, rfl, ne⟩)))
  | all b => exact ⟨b, rfl, recover _ _⟩
  | pi a b off =>
    apply False.elim
    apply bad
    apply fallback
    · rw [Accept, readLeft_pair]; exact off.1
    · rw [Reject, readLeft_pair]; exact .inr off.2

/-- Only the three computational fields used by the diagonal are pinned
down. The membership relation and all positive universes are arbitrary. -/
theorem must_escape (M : Model D) (ap : M.app = app) (code : M.prodCode = pairing)
    (prop : M.univ 0 = tag 3) (he : M.mem e (M.univ 0)) (empty : ∀ r, ¬ M.mem r e) :
    (∃ p, M.mem p (M.univ 0) ∧ ¬ Raw p) ∨
    ∃ b, M.mem (pair (tag 3) b) (M.univ 0) ∧ ¬ M.mem (app b (pair (tag 3) b)) (M.univ 0) := by
  have get (b) (_ : M.PredicateOn (M.univ 0) b) :
      M.app (lam (decode e)) (M.prod (M.univ 0) b) = M.app b (M.prod (M.univ 0) b) := by
    rw [Model.prod, ap, code, prop, app_lam (decode_cont _)]
    exact recover e b
  obtain ⟨p, hp, escape⟩ := Model.diagonal_escape he empty get
  rw [ap, app_lam (decode_cont _)] at escape
  by_cases raw : Raw p
  · obtain ⟨b, rfl, eq⟩ := exception raw (fun eq => escape (eq.symm ▸ he))
    exact .inr ⟨b, hp, fun h => escape (eq.symm ▸ h)⟩
  · exact .inl ⟨p, hp, raw⟩

end Inversion
end FormLang.Stage2.TermKernel.TermAlgebra.Ordered
