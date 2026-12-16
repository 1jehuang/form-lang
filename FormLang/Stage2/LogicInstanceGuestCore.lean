import FormLang.Stage2.LogicRadixGuestRows
import FormLang.Stage2.LogicFormulaGuestCore

/-!
# Slot 12: the original nodes at `parsed`

`Seen` is about the *unmodified* interner rows. Its atom interpretation is
arbitrary, so no choice of symbolic IDs can affect the guest execution. In
particular it is not a certificate on the published frame: at this point
atoms still have their keys and a universal holds a private body pointer.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

def fields (m : RAM) (p : Nat) : Triple :=
  (m (p+524288), m (p+524289), m (p+524290))

structure Original (s : St) (p k a b : Nat) : Prop where
  row : Public s p
  words : fields s.mem p = (k,a,b)

/-- A finite derivation using allocated rows of the original DAG. The
internal placeholder is index zero, not a user-supplied eigenvariable. -/
inductive Seen (e : Nat → Nat) (s : St) : Nat → Formula → Prop where
  | atom {p a} : Original s p 0 a 0 → Seen e s p (.atom (e a))
  | pred {p a x} : Original s p 4 a 0 → Seen e s a (.atom x) → Seen e s p (.indexed x 0)
  | imp {p a b x y} : Original s p 1 a b → Seen e s a x → Seen e s b y → Seen e s p (.imp x y)
  | conj {p a b x y} : Original s p 2 a b → Seen e s a x → Seen e s b y → Seen e s p (.conj x y)
  | all {p a} {body : Body} : Original s p 3 a 0 → Seen e s a (body.specialize 0) →
      Seen e s p (.all body)

variable {s t : St} {e : Nat → Nat} {p q k a b i : Nat} {x y : Formula}
  {addr : Names} {f : Table}

theorem Original.hit (inv : Inv addr s f) (hit : Climb.Hit f k a b p) (small : k < 5) :
    Original s p k a b := by
  have nz := hit.found.symm ▸ hit.live
  have h := inv.physical (a := a) (b := b) (tag := k) nz (by omega)
  rw [hit.found] at h
  exact ⟨hit.found ▸ inv.public nz small, by rw [fields,h.1,h.2.1,h.2.2]⟩

theorem Seen.row (seen : Seen e s p x) : Public s p := by
  cases seen <;> exact Original.row (by assumption)

theorem specialize_inj {u v : Body} (eq : u.specialize i = v.specialize i) : u = v := by
  induction u generalizing v <;> cases v <;> simp [Body.specialize] at eq ⊢
  all_goals first | exact eq | (obtain ⟨l,r⟩ := eq; constructor <;> solve_by_elim)

private theorem Original.eq {k' a' b'} (r : Original s p k a b) (r' : Original s p k' a' b') :
    k = k' ∧ a = a' ∧ b = b' := by simpa using r.words.symm.trans r'.words

theorem Seen.unique (left : Seen e s p x) (right : Seen e s p y) : x = y := by
  induction left generalizing y with
  | atom l | pred l _ _ | imp l _ _ _ _ | conj l _ _ _ _ | all l _ _ =>
    cases right with
    | atom r | pred r _ | imp r _ _ | conj r _ _ | all r _ =>
      obtain ⟨k,a,b⟩ := Original.eq l r
      cases k <;> cases a <;> cases b <;> first
      | rfl
      | (congr 1; apply Formula.atom.inj; solve_by_elim)
      | (congr 1; apply specialize_inj; solve_by_elim)
      | (congr 1 <;> solve_by_elim)

/-- Exactly the syntactic information used by the traversal. It is required
for *every* universal, since the guest scans all public rows. No condition
on a cache, a table, a verdict or the initial contents of scratch RAM. -/
structure Plan where
  src : St
  name : Nat → Nat
  layout : Layout src
  pending : Pending src
  root : Public src (src.regs R.node)
  small : ∀ {p}, Public src p → src.mem (p+524288) < 2^64 ∧
    src.mem (p+524289) < 2^64 ∧ src.mem (p+524290) < 2^64
  binders : ∀ {p}, Public src p → src.mem (p+524288) = 3 → ∃ body, Seen name src p (.all body)

/-- The radix layout bounds even rows that the published goal will not use. -/
theorem small_fields (inv : Inv addr s f) (row : Public s p) :
    s.mem (p+524288) < 2^64 ∧ s.mem (p+524289) < 2^64 ∧ s.mem (p+524290) < 2^64 := by
  obtain ⟨a,k,ptr⟩ := inv.full (.inl row)
  have := inv.layout.range (.inl row)
  obtain ⟨root,it⟩ := inv.rows (show f a k ≠ 0 by omega)
  rw [ptr] at it
  have := root.bounds inv
  have := it.tag
  have := it.right
  rw [it.left]
  omega

namespace Plan

abbrev first (d : Plan) := d.src.mem 5002
abbrev stop (d : Plan) := d.src.regs R.out
abbrev width (d : Plan) := d.src.regs R.indices
abbrev tag (d : Plan) (p : Nat) := d.src.mem (p+524288)
abbrev left (d : Plan) (p : Nat) := d.src.mem (p+524289)
abbrev right (d : Plan) (p : Nat) := d.src.mem (p+524290)
abbrev RowAt (d : Plan) := Public d.src

def offset (d : Plan) (p : Nat) := (p-d.first) / 3
def start (d : Plan) (p : Nat) := 10000 + d.offset p * d.width
abbrev slot (d : Plan) (p i : Nat) := d.start p + i

variable {d : Plan}

theorem bounds (d : Plan) : 524290 ≤ d.first ∧ d.first + 3 ≤ d.stop ∧ d.stop ≤ 1298866 := by
  have h := d.root
  exact ⟨d.layout.first.1, Nat.le_trans (Nat.add_le_add_right h.1 _) h.2.1, d.layout.bounds.2⟩

theorem aligned (d : Plan) : d.stop % 3 = d.first % 3 := by
  obtain ⟨j,eq,_⟩ := d.layout.count
  change d.src.regs R.out % 3 = d.src.mem 5002 % 3
  omega

theorem first_start (d : Plan) : d.start d.first = 10000 := by simp [start,offset]

theorem end_start (d : Plan) : d.start d.stop ≤ 260000 := by
  obtain ⟨j,eq,count⟩ := d.layout.count
  have lim := d.layout.limit
  have off : d.offset d.stop = j := by unfold offset stop first; omega
  rw [start,off]
  rw [Nat.mul_add,Nat.mul_one] at count
  unfold width; omega

theorem step (row : d.RowAt p) : d.start (p+3) = d.start p + d.width := by
  have lo : d.first ≤ p := row.1
  have off : d.offset (p+3) = d.offset p + 1 := by unfold offset; omega
  rw [start,start,off,Nat.succ_mul,Nat.add_assoc]

theorem mono (le : p ≤ q) : d.start p ≤ d.start q := by
  have : d.offset p ≤ d.offset q := by unfold offset; omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _

theorem slot_bounds (row : d.RowAt p) (hi : i < d.width) :
    10000 ≤ d.slot p i ∧ d.slot p i < d.start d.stop := by
  have lim := mono (d := d) (show p+3 ≤ d.stop from row.2.1)
  rw [step row] at lim
  have lo : 10000 ≤ d.start p := Nat.le_add_right _ _
  unfold slot; omega

theorem apart (rp : d.RowAt p) (rq : d.RowAt q) (lt : p < q) : p+3 ≤ q := by
  have := rp.2.2
  have := rq.2.2
  omega

theorem slot_inj {j : Nat} (rp : d.RowAt p) (rq : d.RowAt q) (hi : i < d.width)
    (hj : j < d.width) (eq : d.slot p i = d.slot q j) : p = q ∧ i = j := by
  unfold slot at eq
  rcases Nat.lt_trichotomy p q with lt | rfl | gt
  · have h := mono (d := d) (apart rp rq lt)
    rw [step rp] at h; omega
  · omega
  · have h := mono (d := d) (apart rq rp gt)
    rw [step rq] at h; omega

end Plan
end FormLang.Stage2.LogicParserGuest.Instances
