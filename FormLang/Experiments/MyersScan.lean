import FormLang.Experiments.MyersTwoColumn

namespace FormLang.MyersTwoColumn

/-- A scan layer may use arbitrarily many independent carry bits. At
identical input symbols each bit either resets to a constant or propagates.
This includes binary addition with bit-local operands. -/
def advance {ι : Type} (generate propagate state : ι → Bool) : ι → Bool :=
  fun i => generate i || (propagate i && state i)

theorem stable {ι : Type} (g p s : ι → Bool) :
    advance g p (advance g p s) = advance g p s := by
  funext i
  simp only [advance]
  cases g i <;> cases p i <;> rfl

/-- Starting from an empty text prefix, append two bytes neither of
which matches any of three pattern bytes. All input vertical deltas are
+1. This is the strip for e.g. `aaa` vs `xy`. -/
def miss (h : Int × Int) := step 1 h.1 h.2 false false

theorem witness :
    let first := miss (1, 1)
    let second := miss first.1
    let third := miss second.1
    first.2 = 0 ∧ second.2 = 0 ∧ third.2 = 1 := by decide

/-- A fixed pointwise decoder of the incoming carry bank cannot emit the
last vertical differences on this strip. At this constant symbol the
symbol itself and the outgoing carries can be folded into `decode`.
No restriction on the initial state. Excludes shifts, position masks,
additional state and cascaded scans. -/
theorem no_parallel_scan {ι : Type} (g p s : ι → Bool) (decode : (ι → Bool) → Int) :
    let first := miss (1, 1)
    let second := miss first.1
    let third := miss second.1
    ¬ (decode (advance g p s) = second.2 ∧
       decode (advance g p (advance g p s)) = third.2) := by
  dsimp only
  rw [stable]
  intro h
  exact (by decide : (miss (miss (1, 1)).1).2 ≠
    (miss (miss (miss (1, 1)).1).1).2) (h.1.symm.trans h.2)

end FormLang.MyersTwoColumn

namespace FormLang.MyersTwoColumn

/-- Any fixed block of carry updates has another generate/propagate summary. -/
theorem closed {ι : Type} (g p u v s : ι → Bool) :
    advance u v (advance g p s) = advance (advance u v g) (fun i => v i && p i) s := by
  funext i
  simp only [advance]
  cases u i <;> cases v i <;> rfl

def pad : Nat → Int × Int → Int × Int
  | 0, h => h
  | n+1, h => pad n (miss h).1

theorem pad_fixed (n : Nat) (h : Int × Int) (fix : (miss h).1 = h) : pad n h = h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad, fix, ih]

/-- A marker (zero vertical delta, both mismatches) surrounded by n
ordinary +1 mismatches on each side. Observe only the marker output. -/
def block (n : Nat) (h : Int × Int) : (Int × Int) × Int :=
  let a := pad n h
  let b := step 0 a.1 a.2 false false
  (pad n b.1, b.2)

theorem block_step (n : Nat) (h k : Int × Int) (y : Int)
    (left : (miss h).1 = h) (right : (miss k).1 = k)
    (transition : step 0 h.1 h.2 false false = (k, y)) : block n h = (k, y) := by
  simp [block, pad_fixed n h left, transition, pad_fixed n k right]

/-- Concrete stem: match the first byte, then the second. -/
theorem stem :
    let h := (step 1 1 1 true false).1
    (step 1 h.1 h.2 false true).1 = (-1, -1) := by decide

/-- One padding cell after the marker normalizes (1,-1) to (0,0). -/
theorem repeated_marker (n : Nat) :
    (block (n+1) (-1,-1)).1 = (0,-1) ∧ (block (n+1) (0,-1)).1 = (0,0) := by
  constructor
  · exact congrArg Prod.fst (block_step (n+1) (-1,-1) (0,-1) 1
      (by decide) (by decide) (by decide))
  · have a : (miss (0,-1)).1 = (0,-1) := by decide
    have b : step 0 0 (-1) false false = ((1,-1),1) := by decide
    have c : (miss (1,-1)).1 = (0,0) := by decide
    simp only [block, pad_fixed (n+1) _ a, b]
    rw [pad, c, pad_fixed n (0,0) (by decide)]

def probeY (h : Int × Int) := (step 1 h.1 h.2 false true).2

/-- A suffix matching the second byte distinguishes one marker from two.
Even with local context, if repeating the block induces the same independent
bank update and the suffix has the same decoder, both cannot be right. -/
theorem no_block_scan {ι : Type} (n : Nat) (g p s : ι → Bool) (decode : (ι → Bool) → Int) :
    let first := block (n+1) (-1,-1)
    let second := block (n+1) first.1
    ¬ (decode (advance g p s) = probeY first.1 ∧
       decode (advance g p (advance g p s)) = probeY second.1) := by
  obtain ⟨a, b⟩ := repeated_marker n
  dsimp only
  rw [a, b, stable]
  intro h
  exact (by decide : probeY (0,-1) ≠ probeY (0,0)) (h.1.symm.trans h.2)

end FormLang.MyersTwoColumn
