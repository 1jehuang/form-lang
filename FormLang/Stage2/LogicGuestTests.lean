import FormLang.Stage2.LogicGuest

/-! Regression applications of the general execution theorem. Only the
small structural witnesses and the corresponding packed checks are reduced.
No formulas, certificates or clean scratch RAM are needed. -/
namespace FormLang.Stage2.LogicGuest.Tests
open Isa SelfHost AffineGuest LogicCheck LogicCheck.Regression

private def listed (w : Frame) (ps : List Nat) :=
  decide (base + w.length ≤ window) && w.all (fun x => decide (x < 2^64)) &&
  (w[1]?).any (fun p => decide (p ∈ ps)) && (script w).isSome &&
  ps.all fun p => (triple w p).any fun (tag,a,b) =>
    (if tag = 1 ∨ tag = 2 then decide (a ∈ ps ∧ b ∈ ps) else true) &&
    (if tag = 3 then (List.range b).all fun k => (word w (a+k)).any fun q => decide (q ∈ ps)
     else true)

private theorem listed_framed {w ps} (h : listed w ps = true) : Framed w := by
  simp only [listed, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true,
    Option.isSome_iff_exists, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨size,words⟩,root,entry,valid⟩,stream⟩,nodes⟩ := h
  refine ⟨⟨fun p => p ∈ ps,root,⟨size,words,?_,?_,?_⟩,entry,valid⟩,stream⟩
  · intro p hp
    obtain ⟨⟨tag,a,b⟩,read,_⟩ := nodes p hp
    exact ⟨tag,a,b,read⟩
  · intro p tag a b hp read kind
    obtain ⟨_,same,child,_⟩ := nodes p hp
    cases Option.some.inj (read.symm.trans same)
    simpa [kind] using child
  · intro p t n i hp read pos le
    obtain ⟨_,same,_,row⟩ := nodes p hp
    cases Option.some.inj (read.symm.trans same)
    simp only [↓reduceIte, List.all_eq_true, Option.any_eq_true, decide_eq_true_eq] at row
    exact row (i-1) (List.mem_range.mpr (by omega))

private def dirty (w : Frame) : MSt :=
  ⟨fun _ => 2^64-1, fun p => (word w p).getD (2^64-1)⟩

private def Returns (w : Frame) (v : Nat) :=
  ∃ p t, Front.parse text = some p ∧ Exec p (dirty w) t ∧ At t.mem base w ∧ t.mem 524287 = v

private theorem returns {w : Frame} (ps : List Nat) (valid : listed w ps = true)
    {v : Nat} (bit : (check w).toNat = v) : Returns w v := by
  have input : At (dirty w).mem base w := by
    intro i hi
    simp [dirty, word, List.getElem?_eq_getElem hi]
  rw [← bit]
  exact run_source (listed_framed valid) input

private theorem all_eight : Returns indexedFrame 1 := by
  apply returns [524341,524347,524350,524353,524356,524359,524362,524365] <;> decide +kernel

private theorem global_counter : Returns (siblings 2) 1 ∧ Returns (siblings 1) 0 := by
  constructor <;> apply returns [524320,524323,524326,524329,524332,524335] <;> decide +kernel

-- (∀ x. A) → ((∀ y. A) → B) → ∀ z. B. After applying the second
-- hypothesis and generalizing again, `at 1 1` must follow link 2 → 1.
private theorem ancestor : Returns
    [7,524329, 0,0,0, 0,0,0, 6,0,1, 3,2,0, 6,0,2, 7,1,1, 2,3,0,
     0,0,0, 0,0,0, 3,524332,2, 1,524317,524314, 3,524334,2, 1,524320,524323,
     1,524317,524326, 524311,524311,524314,524314] 1 := by
  apply returns [524311,524314,524317,524320,524323,524326,524329] <;> decide +kernel

-- The first child pushes an index. The second must not see it.
private theorem sibling_escape : Returns
    [7,524320, 0,0,0, 1,0,0, 6,0,1, 7,1,1, 2,2,0, 7,1,1, 2,2,0,
     0,0,0, 3,524323,1, 2,524314,524311, 1,524314,524317, 524311] 0 := by
  apply returns [524311,524314,524317,524320] <;> decide +kernel

-- The old first-child hypothesis still occupies word 24001, but the
-- second child's context is empty.
private theorem stale_prefix : Returns
    [4,524308, 1,0,0, 0,0,0, 2,1,0, 2,1,0, 0,0,0, 1,524302,524302, 2,524305,524302] 0 := by
  apply returns [524302,524305,524308] <;> decide +kernel

private theorem aliased_mp : Returns
    [2,524302, 0,0,0, 5,1,1, 0,0,0, 1,524296,524296, 1,524299,524296] 0 := by
  apply returns [524296,524299,524302] <;> decide +kernel

-- Empty rows can have arbitrary table pointers: the load is guarded.
private theorem empty_table : Returns [1,524293, 6,0,1, 3,2^64-1,0] 0 := by
  apply returns [524293] <;> decide +kernel

private theorem no_tactics : Returns [0,524290, 0,0,0] 0 := by
  apply returns [524290] <;> decide +kernel

-- Split even after popping the last goal. The uninitialized sentinel
-- scope word can be read and copied, but cannot revive the verdict.
private theorem extra_split : Returns
    [3,524302, 0,0,0, 2,1,0, 1,0,0, 0,0,0, 1,524299,524299] 0 := by
  apply returns [524299,524302] <;> decide +kernel

private theorem word_boundary :
    Returns [2,524299, 0,2^64-1,2^64-1, 2,1,2^64-1, 0,0,0, 1,524296,524296] 1 ∧
    Returns [2,524299, 0,0,0, 2,2^64-1,0, 0,0,0, 1,524296,524296] 0 := by
  constructor <;> apply returns [524296,524299] <;> decide +kernel

-- A redirected but structurally readable row is enough to fool the raw
-- checker. This is why a source interpretation still needs correspondence.
private theorem forged : Returns (mismatch 524323) 1 := by
  apply returns [524308,524317,524320,524323] <;> decide +kernel

end FormLang.Stage2.LogicGuest.Tests
