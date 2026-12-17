import FormLang.Stage2.TermUniverseSemanticInv
import FormLang.Stage2.TermOpenAlgebraOrder

/-!
# Positive observations of neutral probes and semantic codes

The three judgments below form one strictly positive inductive definition.
`Code` reads a type code, `Read` observes an argument on canonical probes,
and `Trace` follows the applications of a distinguished neutral probe.
None quantifies over the actual realizers of an interpreted type. In
particular the tests in `product` are fixed before defining `Code`.
-/
namespace FormLang.Stage2.TermKernel.Sizes

universe u

inductive Label (V : Type u) where
  | sort (n : Nat)
  | pi
  | probe (A v : V)

inductive Claim (R V : Type u) where
  | code (a : R) (A : V)
  | read (A : V) (r : R) (v : V)
  | trace (T z : V) (xs : List R) (A v : V)

variable {V R : Type u} [LE R] (H : Sizes V) (L : NeutralOrder R (Label V))

def probe (A v : V) : R := L.atom (.probe A v)

def spine (A v : V) (xs : List R) : R := xs.foldl L.app (probe L A v)

def product (a b : R) : R := L.app (L.app (L.atom .pi) a) b

inductive Observe : Claim R V → Prop where
  | sort (n : Nat) : Observe (.code (L.atom (.sort n)) (H.univ n))
  | product {a b A B} : Observe (.code a A) →
      (∀ x, H.elems A x → Observe (.code (L.app b (probe L A x)) (B x))) →
      Observe (.code (product L a b) (H.pi A B))
  | neutral {T z xs i A} : Observe (.trace T z xs (H.univ i) A) →
      Observe (.code (spine L T z xs) A)
  | join {r s A} : Observe (.code r A) → Observe (.code s A) → Observe (.code (L.join r s) A)
  | full (r : R) : Observe (.read H.unit r (H.tag 0))
  | ranked {i r A} : H.level i A → Observe (.code r A) → Observe (.read (H.univ i) r A)
  | function {A B r v} : H.Fits A B → H.maps A B v →
      (∀ x, H.elems A x → Observe (.read (B x) (L.app r (probe L A x)) (H.get v x))) →
      Observe (.read (H.arrow A B) r v)
  | start (A v : V) : Observe (.trace A v [] A v)
  | apply {T z xs A B f r v} : H.Fits A B → H.elems A v →
      Observe (.trace T z xs (H.arrow A B) f) → Observe (.read A r v) →
      Observe (.trace T z (xs ++ [r]) (B v) (H.get f v))

abbrev Code (a : R) (A : V) := H.Observe L (.code a A)
abbrev Read (A : V) (r : R) (v : V) := H.Observe L (.read A r v)
abbrev Trace (T z : V) (xs : List R) (A v : V) := H.Observe L (.trace T z xs A v)

/-- A single root of an observed code. The join rule does not occur
here, so comparison with a join can use the neutral algebra's finite
cover law. -/
def Root (C : V) : Label V → List R → Prop
  | .sort n, [] => C = H.univ n
  | .pi, [a, b] => ∃ A B, H.Code L a A ∧
      (∀ x, H.elems A x → H.Code L (L.app b (probe L A x)) (B x)) ∧ C = H.pi A B
  | .probe T z, xs => ∃ i, H.Trace L T z xs (H.univ i) C
  | _, _ => False

variable {H L} {A B T z v : V} {a b r s : R} {xs ys : List R} {i : Nat}

theorem code_cover (h : H.Code L a A) : Cover L.app L.join L.atom (H.Root L A) a := by
  unfold Code at h
  generalize eq : Claim.code a A = c at h
  induction h generalizing a A with
  | sort n =>
    cases eq
    refine Cover.head (P := H.Root L _) (i := Label.sort n) (xs := []) ?_
    rfl
  | @product a b U W dom fam =>
    cases eq
    refine Cover.head (P := H.Root L _) (i := Label.pi) (xs := [a, b]) ?_
    exact ⟨_, _, dom, fam, rfl⟩
  | @neutral T z xs i _ h =>
    cases eq
    refine Cover.head (P := H.Root L _) (i := Label.probe T z) (xs := xs) ?_
    exact ⟨_, h⟩
  | join _ _ ih ik => cases eq; exact .join (ih rfl) (ik rfl)
  | full | ranked | function | start | apply => cases eq

theorem read_unit (h : H.Read L A r v) (e : A = H.unit) : v = H.tag 0 := by
  cases h with
  | full => rfl
  | ranked => exact False.elim (univ_ne_unit e)
  | function => exact False.elim (arrow_ne_unit e)

theorem read_univ (h : H.Read L A r v) (e : A = H.univ i) : H.Code L r v := by
  cases h with
  | full => exact False.elim (univ_ne_unit e.symm)
  | ranked _ k => exact k
  | function => exact False.elim (arrow_ne_univ e)

theorem read_arrow {b : V → V} (h : H.Read L B r v) (ok : H.Fits A b) (e : B = H.arrow A b) :
    H.maps A b v ∧ ∀ x, H.elems A x → H.Read L (b x) (L.app r (probe L A x)) (H.get v x) := by
  cases h with
  | full => exact False.elim (arrow_ne_unit e.symm)
  | ranked => exact False.elim (arrow_ne_univ e.symm)
  | function fit values all =>
    cases arrow_dom e
    constructor
    · rw [← ok.elems_arrow, ← e, fit.elems_arrow]
      exact values
    · exact fun x hx => fit.arrow_inj ok e hx ▸ all x hx

end FormLang.Stage2.TermKernel.Sizes
