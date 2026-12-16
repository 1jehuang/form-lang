import FormLang.Stage2.LogicRadixGuestTree

/-!
# The call boundary at `intern` and `result`

`f a (8*b + tag)` is zero or the actual address of the row. The two arenas
are disjoint, contain no holes, and are indexed by **one** forest. Only
exposed dictionary entries, reserved atoms and allocated rows may serve as
roots. In particular no condition is put on RAM for a yet unallocated row.
-/
namespace FormLang.Stage2.LogicParserGuest.Radix
open LogicSource (Bytes)

abbrev Names := Bytes → Nat

def Row (first stop p : Nat) := first ≤ p ∧ p + 3 ≤ stop ∧ p % 3 = first % 3

abbrev Public (s : St) := Row (s.mem 5002) (s.regs R.out)
abbrev Private (s : St) := Row 1550000 (s.mem 5003)

inductive Root (addr : Names) (s : St) : Nat → Prop where
  | unit : Root addr s 1
  | head : Root addr s 2
  | name {w} : addr w ≠ 0 → Root addr s (addr w)
  | formula {p} : Public s p → Root addr s p
  | list {p} : Private s p → Root addr s p

structure Layout (s : St) : Prop where
  first : 524290 ≤ s.mem 5002 ∧ s.mem 5002 ≤ 548866
  count : ∃ j, s.regs R.out = s.mem 5002 + 3*j ∧ s.regs R.n = j*(s.regs R.indices + 1)
  limit : s.regs R.n ≤ 250000
  lists : 1550000 ≤ s.mem 5003 ∧ s.mem 5003 ≤ 1943216 ∧ s.mem 5003 % 3 = 1550000 % 3
  heap : 10000000 ≤ s.regs R.heap ∧ s.regs R.heap ≤ 11600000 ∧ s.regs R.heap % 4 = 0

def Powers (m : RAM) : Prop := ∀ i, i < 24 → m (5010+i) = 2^i

/-- All three words are recovered, including the first operand which the
leaf comparison itself does not read. -/
structure Item (s : St) (a k p : Nat) : Prop where
  tag : s.mem (p+524288) ≤ 5
  left : s.mem (p+524289) = a
  right : s.mem (p+524290) < 1943216
  key : 8*s.mem (p+524290) + s.mem (p+524288) = k
  arena : if s.mem (p+524288) = 5 then Private s p else Public s p

def Forest (addr : Names) (s : St) (f : Table) : Prop :=
  ∃ owner, ∀ a, Root addr s a →
    (s.mem (5000000+a) = 0 ∧ ∀ k, f a k = 0) ∨
    Tree s.mem owner (s.regs R.heap) a (f a) 24 0 (s.mem (5000000+a))

structure Inv (addr : Names) (s : St) (f : Table) : Prop where
  names : ∀ {w}, addr w ≠ 0 → 3000000 ≤ addr w ∧ addr w < 5000000
  layout : Layout s
  pending : s.mem 524286 = 1 ∧ s.mem 524287 = 0
  powers : Powers s.mem
  rows : ∀ {a k}, f a k ≠ 0 → Root addr s a ∧ Item s a k (f a k)
  full : ∀ {p}, Public s p ∨ Private s p → ∃ a k, f a k = p
  forest : Forest addr s f

abbrev key (s : St) := 8*s.regs R.b + s.regs R.tag

def enter (f : Table) (a k p : Nat) : Table :=
  fun x y => if x = a then Isa.upd (f x) k p y else f x y

def Extends (f g : Table) : Prop := ∀ {a k}, f a k ≠ 0 → g a k = f a k

/-- `q`, `ch`, `key`, `name`, `bit` and `slot` are scratch. The remaining
exceptions are the allocation counters and return value. -/
abbrev Kept (r : Fin 23) := r ≠ R.q ∧ r ≠ R.ch ∧ r ≠ R.key ∧ r ≠ R.name ∧ r ≠ R.bit ∧
  r ≠ R.slot ∧ r ≠ R.n ∧ r ≠ R.heap ∧ r ≠ R.out ∧ r ≠ R.node

/-- The one old link which may be replaced: not an arbitrary heap word. -/
def Slot (h a l : Nat) := l = 5000000+a ∨
  (10000000 ≤ l ∧ l < h ∧ (l % 4 = 2 ∨ l % 4 = 3))

structure Added (s t : St) (f g : Table) : Prop where
  miss : f (s.regs R.a) (key s) = 0
  update : g = enter f (s.regs R.a) (key s) (t.regs R.node)
  counts : if s.regs R.tag = 5 then
      t.regs R.node = s.mem 5003 ∧ t.mem 5003 = s.mem 5003 + 3 ∧
        t.regs R.n = s.regs R.n ∧ t.regs R.out = s.regs R.out
    else t.regs R.node = s.regs R.out ∧ t.mem 5003 = s.mem 5003 ∧
        t.regs R.n = s.regs R.n + s.regs R.indices + 1 ∧ t.regs R.out = s.regs R.out + 3
  empty : t.mem (5000000+t.regs R.node) = 0
  writes : ∃ l, Slot (s.regs R.heap) (s.regs R.a) l ∧
    (t.regs R.heap = s.regs R.heap ∨ t.regs R.heap = s.regs R.heap + 4) ∧
    ∀ j, j ≠ 5003 → (j < t.regs R.node + 524288 ∨ t.regs R.node + 524291 ≤ j) →
      j ≠ 5000000 + t.regs R.node → j ≠ l →
      (j < s.regs R.heap ∨ t.regs R.heap ≤ j) → t.mem j = s.mem j

structure Returns (s t : St) (f g : Table) : Prop where
  regs : ∀ r, Kept r → t.regs r = s.regs r
  extendsTable : Extends f g
  found : g (s.regs R.a) (key s) = t.regs R.node
  live : t.regs R.node ≠ 0
  outcome : (g = f ∧ t.mem = s.mem ∧ t.regs R.out = s.regs R.out ∧
    t.regs R.n = s.regs R.n ∧ t.regs R.heap = s.regs R.heap) ∨ Added s t f g
  frame : ∀ j, j ≠ 5003 →
    (j < s.regs R.out + 524288 ∨ 2467504 ≤ j ∧ j < 5000000) → t.mem j = s.mem j

/-- Frame needed by `read_formula` and its stack and three-pass bookkeeping. -/
def Local (i : Nat) := (5004 ≤ i ∧ i ≤ 5006) ∨ (6000 ≤ i ∧ i ≤ 6259)

variable {addr : Names} {s t : St} {f g : Table} {a k p : Nat}

theorem Layout.bounds (l : Layout s) : s.mem 5002 ≤ s.regs R.out ∧ s.regs R.out ≤ 1298866 := by
  obtain ⟨j,out,n⟩ := l.count
  have := l.first
  have := l.limit
  rw [Nat.mul_add,Nat.mul_one] at n
  omega

theorem Item.row (it : Item s a k p) : Public s p ∨ Private s p := by
  have := it.arena
  split at this
  · exact .inr this
  · exact .inl this

theorem Layout.range (l : Layout s) (r : Public s p ∨ Private s p) : 524290 ≤ p ∧ p+3 ≤ 1943216 := by
  have := l.bounds
  have := l.first
  have := l.lists
  unfold Public Private Row at r
  omega

theorem Inv.root (inv : Inv addr s f) (nz : f a k ≠ 0) : Root addr s (f a k) :=
  (inv.rows nz).2.row.elim Root.formula Root.list

theorem Inv.bound (inv : Inv addr s f) (a k : Nat) : f a k < 1943216 := by
  by_cases nz : f a k = 0
  · rw [nz]; decide
  have := inv.layout.range (inv.rows nz).2.row
  omega

theorem Root.bounds (root : Root addr s a) (inv : Inv addr s f) : a < 5000000 := by
  cases root with
  | unit | head => decide
  | name live => exact (inv.names live).2
  | formula r => have := inv.layout.range (.inl r); omega
  | list r => have := inv.layout.range (.inr r); omega

theorem Returns.first (ret : Returns s t f g) : t.mem 5002 = s.mem 5002 :=
  ret.frame _ (by decide) (.inl (by omega))

theorem Extends.trans {h : Table} (fg : Extends f g) (gh : Extends g h) : Extends f h := by
  intro a k nz
  rw [gh (by rwa [fg nz]),fg nz]

end FormLang.Stage2.LogicParserGuest.Radix
