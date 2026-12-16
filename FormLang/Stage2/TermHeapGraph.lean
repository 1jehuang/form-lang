import FormLang.Stage2.TermCompact
import FormLang.Stage2.TermKernelDepth

/-!
# Denotation of six-word term records

`Rep` follows actual word pointers, not a pure map of interned terms. It
ignores mutable links and bucket heads, permits sharing and does not require
that equal terms have equal addresses. `Cached` is a *local* condition on
word 5, using precisely the loads and saturating decrement at `free_start`.
Neither the tree fold nor the validity of the cutoff test is a premise.

`Heap` gives sufficient first-order row checks for obtaining normal inputs.
The rewrite proof can also start from individual represented normal operands.
Only `Cached` will be required of the final heap, not its normality, order,
typing, lookup completeness or canonicality. As in `TermMemo`, all value
arithmetic is on Nat. This does not justify replacing it with wrapping words.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact TermKernel

/-- The graph of a finite unfolding. In particular a cycle cannot be used
as evidence, and both edges of an application have to be represented. -/
inductive Rep (s : World) : Nat → Term → Prop where
  | sort {p u} : Row s ⟨0,u,0⟩ p → Rep s p (.sort u)
  | var {p i} : Row s ⟨1,i,0⟩ p → Rep s p (.var i)
  | pi {p a b} : Ptr s.len p → s.mem p = 2 →
      Rep s (s.mem (p+1)) a → Rep s (s.mem (p+2)) b → Rep s p (.pi a b)
  | lam {p a b} : Ptr s.len p → s.mem p = 3 →
      Rep s (s.mem (p+1)) a → Rep s (s.mem (p+2)) b → Rep s p (.lam a b)
  | app {p f x} : Ptr s.len p → s.mem p = 4 →
      Rep s (s.mem (p+1)) f → Rep s (s.mem (p+2)) x → Rep s p (.app f x)

/-- A normal operand, not a claim about a computation. -/
structure Stored (s : World) (p : Nat) (t : Term) : Prop where
  rep : Rep s p t
  normal : t.Normal

variable {s u : World} {p q i d : Nat} {t x : Term}

theorem Rep.ptr (h : Rep s p t) : Ptr s.len p := by
  cases h with
  | sort r | var r => exact r.ptr
  | pi hp | lam hp | app hp => exact hp

theorem Rep.old (h : Rep s p t) (grow : Old s u) : Rep u p t := by
  induction h with
  | sort r => exact .sort (r.old grow)
  | var r => exact .var (r.old grow)
  | pi hp tag _ _ l r | lam hp tag _ _ l r | app hp tag _ _ l r =>
    constructor
    · exact hp.mono grow.grow
    · exact (grow.tag hp).trans tag
    · rw [grow.same _ hp 1 (by decide)]; exact l
    · rw [grow.same _ hp 2 (by decide)]; exact r

theorem Stored.old (h : Stored s p t) (grow : Old s u) : Stored u p t :=
  ⟨h.rep.old grow, h.normal⟩

def tag : Term → Nat
  | .sort _ => 0
  | .var _ => 1
  | .pi .. => 2
  | .lam .. => 3
  | .app .. => 4

theorem Rep.tag_eq (h : Rep s p t) : s.mem p = tag t := by
  cases h with
  | sort r | var r => exact r.tag
  | pi _ e | lam _ e | app _ e => exact e

theorem Rep.notLam (h : Rep s p t) : t.NotLam ↔ s.mem p ≠ 3 := by
  rw [h.tag_eq]; cases t <;> simp [Term.NotLam, tag]

/-- Sound direction for the pointer comparisons at `apply` and `compare`.
No interner injectivity or hypothesis that the operands are equal as terms. -/
theorem Rep.unique (h : Rep s p t) (other : Rep s p x) : t = x := by
  have same := h.tag_eq.symm.trans other.tag_eq
  induction h generalizing x with
  | sort a | var a =>
    cases other with
    | sort b | var b =>
      first | exact congrArg _ (a.a.symm.trans b.a) | simp [tag] at same
    | pi | lam | app => simp [tag] at same
  | pi _ _ ha hb l r | lam _ _ ha hb l r | app _ _ ha hb l r =>
    cases other with
    | sort | var => simp [tag] at same
    | pi _ _ a b | lam _ _ a b | app _ _ a b =>
      simp [tag] at same <;>
      rw [l a (ha.tag_eq.symm.trans a.tag_eq), r b (hb.tag_eq.symm.trans b.tag_eq)]

theorem Rep.same (h : Rep s p t) (other : Rep s q x) (eq : p = q) : t.same x = true := by
  subst q; exact Term.same_iff.mpr (h.unique other)

/-- `free_start` through `free_index` for a newly allocated triple. -/
def freeWord (m : Mem) (tr : Triple) : Nat :=
  if tr.tag = 0 then 0 else
  if tr.tag = 1 then tr.a else
  let q := m (tr.b+5)
  let q := if tr.tag = 4 then q else q-1
  if q ≥ m (tr.a+5) then q else m (tr.a+5)

def read (m : Mem) (p : Nat) : Triple := ⟨m p, m (p+1), m (p+2)⟩

def CacheAt (m : Mem) (p : Nat) := m (p+5) = freeWord m (read m p)

def Cached (s : World) := ∀ ⦃p⦄, Ptr s.len p → CacheAt s.mem p

def NoRedex (s : World) := ∀ ⦃p⦄, Ptr s.len p → s.mem p = 4 → s.mem (s.mem (p+1)) ≠ 3

/-- Syntactic row checks only. Sort levels and positive one-based indices
fit a word. All children lie earlier in the same six-word arena. -/
structure Shape (s : World) : Prop where
  cap : s.len ≤ capacity
  tags : ∀ i, i < s.len → (row s.mem i).tag ≤ 4
  atom : ∀ i, i < s.len → (row s.mem i).tag < 2 →
    (row s.mem i).b = 0 ∧ (row s.mem i).a < 2^64 ∧
    ((row s.mem i).tag = 1 → 0 < (row s.mem i).a)
  older : ∀ i, i < s.len → 2 ≤ (row s.mem i).tag →
    ∃ a b, a < i ∧ b < i ∧ (row s.mem i).a = addr a ∧ (row s.mem i).b = addr b

structure Heap (s : World) : Prop extends Shape s where
  cached : Cached s
  safe : NoRedex s

/-- Derive the mathematical maximum free index from the local equations. -/
theorem Rep.free (h : Rep s p t) (cache : Cached s) : s.mem (p+5) = t.free := by
  induction h with
  | sort r => simpa [CacheAt, read, freeWord, r.tag, Term.free] using cache r.ptr
  | var r => simpa [CacheAt, read, freeWord, r.tag, r.a, Term.free] using cache r.ptr
  | pi hp e _ _ l r | lam hp e _ _ l r | app hp e _ _ l r =>
    simpa [CacheAt, read, freeWord, e, l, r, Term.free, Nat.max_def] using cache hp

theorem Rep.skip (h : Rep s p t) (cache : Cached s) (test : s.mem (p+5) ≤ d) (n x) :
    t.shift n d = t ∧ t.subst x d = t := by
  rw [h.free cache] at test; exact Term.skip test n x

theorem Rep.normal (h : Rep s p t) (ok : NoRedex s) : t.Normal := by
  induction h with
  | sort | var => trivial
  | pi _ _ _ _ l r | lam _ _ _ _ l r => exact ⟨l, r⟩
  | app hp e fn _ l r => exact ⟨l, r, fn.notLam.mpr (ok hp e)⟩

/-- Obtain a tree from row checks, not from a supplied decoder. -/
theorem Shape.rep (shape : Shape s) (hp : Ptr s.len p) : ∃ t, Rep s p t := by
  obtain ⟨i, hi, cap, rfl⟩ := hp
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have ptr : Ptr s.len (addr i) := ⟨i, hi, cap, rfl⟩
    have bound := shape.tags i hi
    by_cases leaf : (row s.mem i).tag < 2
    · have b := (shape.atom i hi leaf).1
      rcases (show (row s.mem i).tag = 0 ∨ (row s.mem i).tag = 1 by omega) with e|e
      · exact ⟨_, .sort ⟨ptr, e, rfl, b⟩⟩
      · exact ⟨_, .var ⟨ptr, e, rfl, b⟩⟩
    obtain ⟨a,b,ha,hb,ea,eb⟩ := shape.older i hi (by omega)
    obtain ⟨x,l⟩ := ih a ha (by omega) (by omega)
    obtain ⟨y,r⟩ := ih b hb (by omega) (by omega)
    rw [← ea] at l
    rw [← eb] at r
    rcases (show (row s.mem i).tag = 2 ∨ (row s.mem i).tag = 3 ∨ (row s.mem i).tag = 4 by omega)
      with e|e|e
    · exact ⟨_, .pi ptr e l r⟩
    · exact ⟨_, .lam ptr e l r⟩
    · exact ⟨_, .app ptr e l r⟩

theorem Heap.stored (heap : Heap s) (hp : Ptr s.len p) : ∃ t, Stored s p t := by
  obtain ⟨t, e⟩ := heap.rep hp
  exact ⟨t, e, e.normal heap.safe⟩

theorem Shape.index (h : Shape s) (r : Row s ⟨1,i,0⟩ p) : 0 < i ∧ i < 2^64 := by
  obtain ⟨k, hk, _, rfl⟩ := r.ptr
  have e : (row s.mem k).tag = 1 := r.tag
  obtain ⟨_, bound, pos⟩ := h.atom k hk (by omega)
  rw [← show s.mem (addr k+1) = i from r.a]
  exact ⟨pos e, bound⟩

theorem Rep.free_lt (h : Rep s p t) (shape : Shape s) : t.free < 2^64 := by
  induction h with
  | sort => exact (by decide : 0 < 2^64)
  | var r => exact (shape.index r).2
  | pi _ _ _ _ l r | lam _ _ _ _ l r | app _ _ _ _ l r =>
    rw [Term.free]; omega

theorem Rep.scoped_iff (h : Rep s p t) (shape : Shape s) (cache : Cached s) :
    t.Scoped d ↔ s.mem (p+5) ≤ d := by
  rw [h.free cache]
  refine ⟨Term.Scoped.free_le, ?_⟩
  induction h generalizing d with
  | sort => exact fun _ => trivial
  | var r => exact fun le => ⟨(shape.index r).1, le⟩
  | pi _ _ _ _ l r | lam _ _ _ _ l r | app _ _ _ _ l r =>
    rw [Term.free]
    intro le
    exact ⟨l (by omega), r (by omega)⟩

end FormLang.Stage2.TermHeap
