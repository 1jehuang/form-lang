import FormLang.Stage2.LogicParserGuestStreams

/-!
# The compressed trees of the logical parser

A level is *absent in RAM* if all keys lie on the same side. A present
level owns one four-word branch. `owner` is ghost data, not read by the
guest. Together with the actual threshold it separates branches of
different roots and of disjoint subtrees. No ordering of branch addresses
along a path is required: a newer splice can be above or below an old one.
-/
namespace FormLang.Stage2.LogicParserGuest.Radix

abbrev RAM := Nat → Nat
abbrev Table := Nat → Nat → Nat

def band (n lo k : Nat) : Prop := lo ≤ k ∧ k < lo + 2^n

def side (k c : Nat) : Bool := decide (c ≤ k)

def base (n lo : Nat) (d : Bool) := if d then lo + 2^n else lo

def link (p : Nat) (d : Bool) := if d then p + 3 else p + 2

section
variable {k n lo c : Nat} {d : Bool}

theorem side_left : side k c = false ↔ k < c := by simp [side]

theorem side_right : side k c = true ↔ c ≤ k := by simp [side]

theorem band.down (b : band (n+1) lo k) : band n (base n lo (side k (lo+2^n))) k := by
  unfold band at b ⊢
  rw [Nat.pow_succ] at b
  by_cases e : lo + 2^n ≤ k <;> simp [base,side,e] <;> omega

theorem band.up (b : band n (base n lo d) k) : band (n+1) lo k := by
  unfold band at b ⊢
  rw [Nat.pow_succ]
  cases d <;> simp only [base, Bool.false_eq_true, ↓reduceIte] at b <;> omega

theorem band.direction (b : band n (base n lo d) k) : side k (lo+2^n) = d := by
  cases d
  · exact side_left.mpr b.2
  · exact side_right.mpr b.1

end

/-- The physical test and the contents of its first two words. -/
structure Branch (m owner : RAM) (h a n lo p : Nat) : Prop where
  start : 10000000 ≤ p
  bound : p + 4 ≤ h
  aligned : p % 4 = 0
  root : owner p = a
  threshold : m p = lo + 2^n
  bit : m (p+1) = 5010 + n

/-- A nonempty subtree. A terminal can be shared by all its skipped levels.
The table is indexed by the full key, not a hash of the leaf. -/
inductive Tree (m owner : RAM) (h a : Nat) (f : RAM) : Nat → Nat → Nat → Prop where
  | tip {lo p} : 0 < p → p < 10000000 → f lo = p → Tree m owner h a f 0 lo p
  | skip {n lo p d} : Tree m owner h a f n (base n lo d) p →
      (∀ k, band n (base n lo (!d)) k → f k = 0) → Tree m owner h a f (n+1) lo p
  | fork {n lo p} : Branch m owner h a n lo p →
      (∀ d, Tree m owner h a f n (base n lo d) (m (link p d))) →
      Tree m owner h a f (n+1) lo p

/-- Both searches use the same tests. With limit zero only a leaf stops
`descend`. With a nonzero limit a lower branch can stop it as well. -/
inductive Scan (m : RAM) (k limit : Nat) : Nat → Nat → Prop where
  | stop {s} : m s < 10000000 ∨ m (m s+1) < limit → Scan m k limit s s
  | step {s t p d} : m s = p → 10000000 ≤ p → limit ≤ m (p+1) →
      side k (m p) = d → Scan m k limit (link p d) t → Scan m k limit s t

/-- The first unequal half on the powers-of-two walk. The index is the
exponent, not the pointer to its word. -/
inductive Diff (k y : Nat) : Nat → Nat → Nat → Nat → Prop where
  | split {n lo} : side k (lo+2^n) ≠ side y (lo+2^n) →
      Diff k y (n+1) lo n (lo+2^n)
  | same {n lo d i c} : side k (lo+2^n) = d → side y (lo+2^n) = d →
      Diff k y n (base n lo d) i c → Diff k y (n+1) lo i c

variable {m owner f : RAM} {h a k y n lo p s t i c : Nat} {d : Bool}

theorem Diff.lt (e : Diff k y n lo i c) : i < n := by
  induction e with
  | split => exact Nat.lt_succ_self _
  | same _ _ _ ih => exact Nat.lt_succ_of_lt ih

theorem Branch.scan {limit : Nat} (b : Branch m owner h a n lo p) (atSlot : m s = p)
    (before : limit ≤ 5010 + n) (dEq : side k (lo+2^n) = d)
    (tail : Scan m k limit (link p d) t) : Scan m k limit s t :=
  .step atSlot b.start (b.bit.symm ▸ before) (by rw [b.threshold]; exact dEq) tail

theorem Tree.lower (tr : Tree m owner h a f n lo p) :
    p < 10000000 ∨ m (p+1) < 5010+n := by
  induction tr with
  | tip _ lt => exact .inl lt
  | skip _ _ ih => omega
  | fork b => rw [b.bit]; omega

/-- Search with an arbitrary, possibly out-of-band key. Used at the very
first skipped level where the new key leaves the occupied side. -/
theorem Tree.seek (tr : Tree m owner h a f n lo p) (atSlot : m s = p) (k : Nat) :
    ∃ t y, Scan m k 0 s t ∧ band n lo y ∧ f y = m t ∧ 0 < m t ∧ m t < 10000000 := by
  induction tr generalizing s with
  | @tip lo p pos lt eq =>
    rw [← atSlot] at pos lt eq
    exact ⟨s,lo,.stop (.inl lt),⟨Nat.le_refl _,Nat.lt_succ_self _⟩,eq,pos,lt⟩
  | skip _ _ ih =>
    obtain ⟨t,y,scan,inBand,found,pos,lt⟩ := ih atSlot
    exact ⟨t,y,scan,inBand.up,found,pos,lt⟩
  | @fork n lo p b sub ih =>
    obtain ⟨t,y,scan,inBand,found,pos,lt⟩ := ih (side k (lo+2^n)) rfl
    exact ⟨t,y,b.scan atSlot (Nat.zero_le _) rfl scan,inBand.up,found,pos,lt⟩

end FormLang.Stage2.LogicParserGuest.Radix
