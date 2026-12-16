import FormLang.Stage2.LogicRadixGuestFrame

/-!
# Locality of a radix splice

The replaced incoming link is either the tree's root or a child word of
one particular branch. `Outside` excludes aliasing with descendants by
threshold rather than by address order. `Splice` describes the net effect
of `fork`, `forked`, and `record` on the old root and branch words.
-/
namespace FormLang.Stage2.LogicParserGuest.Radix

structure Outside (m owner : RAM) (h a n lo s : Nat) : Prop where
  slot : Slot h a s
  away : ∀ p, Inside m owner h a n lo p → s < p ∨ p+4 ≤ s

def Below (m owner : RAM) (h a n lo s t : Nat) : Prop :=
  t = s ∨ ∃ p d, Inside m owner h a n lo p ∧ t = link p d

structure Splice (m m' : RAM) (h a k t i c x : Nat) : Prop where
  lower : 10000000 ≤ h
  aligned : h % 4 = 0
  pos : 0 < x
  leaf : x < 10000000
  parent : m' t = h
  threshold : m' h = c
  bit : m' (h+1) = 5010+i
  newChild : m' (link h (side k c)) = x
  oldChild : m' (link h (!side k c)) = m t
  frame : ∀ j, (j = 5000000+a ∨ 10000000 ≤ j ∧ j < h) → j ≠ t → m' j = m j

/-- A search certificate retains the exact target, bit and threshold, and
can reconstruct the tree after those particular writes. -/
structure Edit (m owner : RAM) (h a : Nat) (f : RAM) (k n lo s t i c : Nat) : Prop where
  below : Below m owner h a n lo s t
  fix : ∀ {m' x}, Outside m owner h a n lo s → Splice m m' h a k t i c x →
    Tree m' (Isa.upd owner h a) (h+4) a (Isa.upd f k x) n lo (m' s)

variable {m m' owner f : RAM} {h a n lo p q s t i c k x : Nat} {d e : Bool}

theorem link.range (p : Nat) (d : Bool) : p+2 ≤ link p d ∧ link p d < p+4 := by
  unfold link; split <;> omega

theorem link.injective (p : Nat) (eq : link p d = link p e) : d = e := by
  cases d <;> cases e <;> simp [link] at eq ⊢

theorem Inside.slot (b : Inside m owner h a n lo p) (d : Bool) : Slot h a (link p d) := by
  have := b.start
  have := b.bound
  have := b.aligned
  right; unfold link; split <;> omega

theorem Inside.apart {n' lo' a'} (b : Inside m owner h a n lo p)
    (r : Inside m owner h a' n' lo' q) (ne : p ≠ q) : p+4 ≤ q ∨ q+4 ≤ p := by
  have := b.aligned
  have := r.aligned
  omega

theorem Inside.direction (b : Inside m owner h a n (base n lo d) p) :
    side (m p) (lo+2^n) = d := band.direction ⟨Nat.le_of_lt b.low,b.high⟩

theorem Branch.separate (b : Branch m owner h a n lo p)
    (r : Inside m owner h a n (base n lo d) q) : p+4 ≤ q ∨ q+4 ≤ p := by
  apply b.inside.apart r
  rintro rfl
  have := r.low
  have := r.high
  have := b.threshold
  cases d <;> simp [base] at * <;> omega

theorem Branch.outside (b : Branch m owner h a n lo p) (d : Bool) :
    Outside m owner h a n (base n lo d) (link p d) := by
  refine ⟨b.inside.slot d,fun q r => ?_⟩
  have := b.separate r
  have := link.range p d
  omega

theorem Outside.down (o : Outside m owner h a (n+1) lo s) (d : Bool) :
    Outside m owner h a n (base n lo d) s := ⟨o.slot,fun p b => o.away p b.up⟩

theorem Below.slot (r : Below m owner h a n lo s t) (sl : Slot h a s) : Slot h a t := by
  rcases r with rfl | ⟨_,d,b,rfl⟩
  · exact sl
  · exact b.slot d

theorem Below.up (r : Below m owner h a n (base n lo d) s t) :
    Below m owner h a (n+1) lo s t := by
  rcases r with eq | ⟨p,e,b,eq⟩
  · exact .inl eq
  · exact .inr ⟨p,e,b.up,eq⟩

theorem Below.fork (r : Below m owner h a n (base n lo d) (link p d) t)
    (b : Branch m owner h a n lo p) : ∃ q e,
    Inside m owner h a (n+1) lo q ∧ t = link q e := by
  rcases r.up with eq | hit
  · exact ⟨p,d,b.inside,eq⟩
  · exact hit

theorem Below.parent (r : Below m owner h a n (base n lo d) (link p d) t)
    (b : Branch m owner h a n lo p) : t = link p d ∨ t < p ∨ p+4 ≤ t := by
  rcases r with eq | ⟨q,e,bi,rfl⟩
  · exact .inl eq
  · have := b.separate bi
    have := link.range q e
    omega

theorem Below.sibling (r : Below m owner h a n (base n lo d) (link p d) t)
    (b : Branch m owner h a n lo p) (ne : e ≠ d)
    (bi : Inside m owner h a n (base n lo e) q) : t < q ∨ q+4 ≤ t := by
  rcases r with rfl | ⟨j,y,bj,rfl⟩
  · have := b.separate bi
    have := link.range p d
    omega
  · have apart := bi.apart bj (fun eq => ne (bi.direction.symm.trans (eq.symm ▸ bj.direction)))
    have := link.range j y
    omega

theorem Splice.move (w : Splice m m' h a k t i c x) (old : Tree m owner h a f n lo p)
    (away : ∀ q, Inside m owner h a n lo q → t < q ∨ q+4 ≤ t)
    (out : ¬ band n lo k) : Tree m' (Isa.upd owner h a) (h+4) a (Isa.upd f k x) n lo p := by
  refine old.move (by omega) ?_ ?_
  · intro q b
    have := b.bound
    have := b.start
    have := away q b
    exact ⟨ite_eq_right (show q ≠ h by omega),fun j l u => w.frame j (.inr (by omega)) (by omega)⟩
  · exact fun j r => ite_eq_right (show j ≠ k from fun eq => out (eq ▸ r))

/-- A whole side represented by a single pointer and no branch at all. -/
theorem Tree.singleton (b : band n lo k) (pos : 0 < x) (lt : x < 10000000)
    (empty : ∀ j, band n lo j → f j = 0) : Tree m owner h a (Isa.upd f k x) n lo x := by
  induction n generalizing lo with
  | zero =>
    have eq : lo = k := by unfold band at b; simp only [Nat.pow_zero] at b; omega
    exact .tip pos lt (ite_eq_left eq)
  | succ n ih =>
    refine .skip (ih b.down fun j z => empty j z.up) ?_
    intro j z
    have ne : j ≠ k := by
      rintro rfl
      exact (show ∀ d : Bool, d ≠ !d by decide) _ z.direction
    exact (ite_eq_right ne).trans (empty j z.up)

end FormLang.Stage2.LogicParserGuest.Radix
