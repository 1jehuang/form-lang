import FormLang.Experiments.Utf8Cost
import FormLang.Experiments.Utf8Reads

namespace FormLang.Utf8.Resources
open FormLang.Utf8Min

/-- Flatten adaptive reads to byte probes. At most 32 probes per load,
    including repeated bytes, no other input channel. -/
theorem reads {xs : List UInt8} {t : Reads.Tree} (ok : Reads.Correct xs.length t)
    (v : Valid xs) (loads : Nat) (cap : (Reads.run xs t).2.length ≤ 32 * loads) :
    xs.length ≤ 32 * loads := Nat.le_trans (Reads.lower ok v) cap

/-- Shape of a classifier. Leaves are independently indexed nibble shuffles,
    forks are arbitrary binary instructions. No internal sharing. -/
inductive Shape where
  | leaf (s : Source)
  | fork (a b : Shape)

def sources : Shape → List Source
  | .leaf s => [s]
  | .fork a b => sources a ++ sources b

def gates : Shape → Nat
  | .leaf _ => 0
  | .fork a b => gates a + gates b + 1

-- Load, optional shift, mask, shuffle. Constants ready at entry.
def depth : Shape → Nat
  | .leaf .lo => 3
  | .leaf _ => 4
  | .fork a b => max (depth a) (depth b) + 1

private theorem counts (t : Shape) : (sources t).length = gates t + 1 := by
  induction t with
  | leaf => rfl
  | fork a b ha hb => simp only [sources, List.length_append, gates, ha, hb]; omega

-- Any two sources are insufficient, so all three must occur even with repeats.
private theorem covers {ss : List Source} (ok : sufficient ss) : indices ⊆ ss := by
  intro s _
  apply Classical.byContradiction
  intro absent
  have small : sufficient (indices.erase s) := by
    intro p q h
    apply ok p q
    intro i hi
    have ne : i ≠ s := by rintro rfl; contradiction
    exact h i (by rw [List.mem_erase_of_ne ne]; cases i <;> decide)
  have h := lookup_minimum.2 _ small
  cases s <;> contradiction

private theorem shallow (t : Shape) (h : depth t ≤ 4) :
    (sources t).length = 1 ∨ ∀ i ∈ sources t, i = .lo := by
  cases t with
  | leaf => exact .inl rfl
  | fork a b =>
    have low (x : Shape) (hx : depth x ≤ 3) : sources x = [.lo] := by
      have base (y : Shape) : 3 ≤ depth y := by
        induction y with
        | leaf s => cases s <;> decide
        | fork a b ha hb => rw [depth]; omega
      cases x with
      | leaf s => cases s <;> simp_all only [depth, sources] <;> first | rfl | omega
      | fork l r => rw [depth] at hx; have := base l; omega
    rw [depth] at h
    right
    simp [sources, low a (by omega), low b (by omega)]

private theorem deep (t : Shape) (ok : sufficient (sources t)) : 6 ≤ depth t := by
  have len : 3 ≤ (sources t).length := lookup_minimum.2 _ ok
  have hi := covers ok (show Source.hi ∈ indices by decide)
  have cur := covers ok (show Source.cur ∈ indices by decide)
  cases t with
  | leaf => simp [sources] at len
  | fork a b =>
    rw [depth]
    apply Classical.byContradiction
    intro h
    simp only [sources, List.mem_append, List.length_append] at hi cur len
    rcases shallow a (by omega) with ha | ha <;> rcases shallow b (by omega) with hb | hb
    · omega
    · obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp ha
      rw [hx] at hi cur
      simp only [List.mem_singleton] at hi cur
      grind
    · obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hb
      rw [hx] at hi cur
      simp only [List.mem_singleton] at hi cur
      grind
    · grind

-- Offsets are distances behind the current window. Allow load duplication,
-- but share each high-nibble shift freely across repeated uses.
def offset : Source → Nat
  | .cur => 0
  | _ => 1

structure Block where
  tree : Shape
  loads : List Nat
  enough : sufficient (sources tree)
  fetch : ∀ i ∈ sources tree, offset i ∈ loads
  carry : 2 ∈ loads ∧ 3 ∈ loads

def shifts (t : Shape) :=
  (if Source.hi ∈ sources t then 1 else 0) + (if Source.cur ∈ sources t then 1 else 0)

-- Saturating subtract, rounded average, OR, AND on the carry side. XOR then accumulator OR.
def cost (b : Block) := b.loads.length + shifts b.tree + 2 * (sources b.tree).length +
  gates b.tree + 4 + 2

def span (b : Block) := max (depth b.tree) 4 + 2

theorem floors (b : Block) : 4 ≤ b.loads.length ∧ 3 ≤ (sources b.tree).length ∧
    20 ≤ cost b ∧ 8 ≤ span b := by
  have hi := covers b.enough (show Source.hi ∈ indices by decide)
  have cur := covers b.enough (show Source.cur ∈ indices by decide)
  have sub : [0,1,2,3] ⊆ b.loads := by
    intro i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact b.fetch _ cur
    · exact b.fetch _ hi
    · exact b.carry.1
    · exact b.carry.2
  have ld : 4 ≤ b.loads.length := List.Nodup.length_le_of_subset (by decide) sub
  have n : 3 ≤ (sources b.tree).length := lookup_minimum.2 _ b.enough
  have := counts b.tree
  have := deep b.tree b.enough
  simp only [cost, shifts, ite_eq_left hi, ite_eq_left cur, span]
  omega

/-- Manual transcription of Utf8.step's dataflow, not an assembler theorem. -/
def step : Block where
  tree := .fork (.fork (.leaf .hi) (.leaf .lo)) (.leaf .cur)
  loads := [0,1,2,3]
  enough := lookup_minimum.1
  fetch := by intro i _; cases i <;> decide
  carry := by decide

theorem attained : step.loads.length = 4 ∧ (sources step.tree).length = 3 ∧
    cost step = 20 ∧ span step = 8 := by decide

-- Relax address/control edges and let all independent work start at zero.
-- Only the final OR waits on the previous accumulator.
def chain (b : Block) : Nat → Nat
  | 0 => 0
  | n+1 => max (span b) (chain b n + 1)

theorem accumulated (b : Block) (n : Nat) :
    8 + n ≤ chain b (n+1) ∧ chain step (n+1) = 8 + n := by
  have := (floors b).2.2.2
  have := attained.2.2.2
  induction n with
  | zero => simp only [chain]; omega
  | succ n ih => constructor <;> rw [chain] <;> omega

/-- One repeated block shape, unroll u, six controls including the error check per iteration.
    Capacity ceilings are explicit aggregate assumptions over the entire run. -/
theorem throughput (b : Block) (iters u ticks loadCap shuffleCap instCap : Nat)
    (loads : iters * u * b.loads.length ≤ ticks * loadCap)
    (shuffles : iters * u * (sources b.tree).length ≤ ticks * shuffleCap)
    (issue : iters * (u * cost b + 6) ≤ ticks * instCap) :
    iters * u * 4 ≤ ticks * loadCap ∧ iters * u * 3 ≤ ticks * shuffleCap ∧
    iters * (u * 20 + 6) ≤ ticks * instCap := by
  obtain ⟨l,s,c,_⟩ := floors b
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ l) loads,
    Nat.le_trans (Nat.mul_le_mul_left _ s) shuffles,
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ c) _)) issue⟩

-- GFNI lets a leaf extract a high nibble in one affine instruction. Each
-- leaf still pays one extraction and one shuffle; the two shifts disappear.
def affineCost (b : Block) := b.loads.length + 2 * (sources b.tree).length + gates b.tree + 6

def affineDepth : Shape → Nat
  | .leaf _ => 3
  | .fork a b => max (affineDepth a) (affineDepth b) + 1

def affineSpan (b : Block) := max (affineDepth b.tree) 4 + 2

private theorem compareDepth (t : Shape) : depth t ≤ affineDepth t + 1 := by
  induction t with
  | leaf i => cases i <;> decide
  | fork a b ha hb => rw [depth, affineDepth]; omega

theorem affineFloors (b : Block) : 18 ≤ affineCost b ∧ 7 ≤ affineSpan b := by
  obtain ⟨ld,n,_,_⟩ := floors b
  have := counts b.tree
  have := deep b.tree b.enough
  have := compareDepth b.tree
  unfold affineCost affineSpan
  omega

theorem affineAttained : affineCost step = 18 ∧ affineSpan step = 7 := by decide

theorem affineThroughput (b : Block) (iters u ticks instCap : Nat)
    (issue : iters * (u * affineCost b + 6) ≤ ticks * instCap) :
    iters * (u * 18 + 6) ≤ ticks * instCap :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (affineFloors b).1) _)) issue

end FormLang.Utf8.Resources
