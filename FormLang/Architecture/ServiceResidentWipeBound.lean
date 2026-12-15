import FormLang.Architecture.ServiceResidentWipe

/-! Terminal transfer counts only. Each trace entry is the start of an enclosing
8-byte window for one ordinary RAM transfer (shorter and unaligned allowed).
No aliases, multi-target effects or hardware erase. No cycle or request bound. -/
namespace FormLang.Architecture.ServiceResidentWipe
open BootByteWalk (Bytes)

private def gap (i boundary size : Nat) := if i < boundary then 0 else size

private theorem gap_mono {i j : Nat} (lt : i < j) (boundary size : Nat) :
    gap i boundary size ≤ gap j boundary size := by
  unfold gap
  split <;> split <;> omega

/-- First bytes in address order, skipping the gaps between ranges.
The first three words are store-only. -/
private def representative (i : Nat) : Nat :=
  0x1010c4 + 8*i + gap i 1 (0x101128-0x1010cc) + gap i 3 (0x107000-0x101138) +
    gap i 3075 (0x111000-0x10d000) + gap i 9731 (0x600000-0x11e000)

private theorem spaced {i j : Nat} (lt : i < j) :
    representative i + 8 ≤ representative j := by
  unfold representative
  have step : 0x1010c4 + 8*i + 8 ≤ 0x1010c4 + 8*j := by omega
  simp only [Nat.add_right_comm _ (gap i _ _) 8]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add step
    (gap_mono lt _ _)) (gap_mono lt _ _)) (gap_mono lt _ _)) (gap_mono lt _ _)

private theorem packed (start n : Nat) (xs : List Nat)
    (hit : ∀ i, start ≤ i → i < start+n → Covers xs (representative i)) :
    n ≤ xs.length := by
  induction n generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨p,hp,lo,hi⟩ := hit (start+n) (by omega) (by omega)
    have rest : n ≤ (xs.erase p).length := by
      apply ih
      intro i l u
      obtain ⟨q,hq,lower,upper⟩ := hit i l (by omega)
      have gap := spaced u
      have ne : q ≠ p := by omega
      exact ⟨q,(List.mem_erase_of_ne ne).mpr hq,lower,upper⟩
    rw [List.length_erase_of_mem hp] at rest
    have pos := List.length_pos_of_mem hp
    omega

/-- Only listed stores can change bytes. On all-dirty input every byte in
Written must change, unlike on known clean input. -/
theorem minimum_stores (xs : List Nat) (initial final : Bytes)
    (frame : ∀ a, ¬ Covers xs a → final a = initial a)
    (dirty : ∀ a, Written a → initial a ≠ 0)
    (clean : ∀ a, Written a → final a = 0) : 10243 ≤ xs.length := by
  apply packed 0
  intro i _ hi
  have hw : Written (representative i) := by
    unfold Written Scanned representative gap
    repeat' first | split | omega
  exact Classical.byContradiction fun off => dirty _ hw ((frame _ off).symm.trans (clean _ hw))

/-- Replay contract on a successful fresh verification. The actual list can
be adaptive: fixing the answers along this path suffices to repeat success.
Only Scanned bytes vary, independently of the preceding stores. -/
def FreshSuccess (xs : List Nat) (m : Bytes) : Prop :=
  ∀ residue : Bytes, (∀ a, ¬ Scanned a → residue a = m a) →
    (∀ a, Covers xs a → residue a = m a) → ∀ a, Scanned a → residue a = 0

theorem necessary_read {xs : List Nat} {m : Bytes} (ok : FreshSuccess xs m)
    {a : Nat} (inside : Scanned a) : Covers xs a := by
  apply Classical.byContradiction
  intro missed
  let bad : Bytes := fun x => if x = a then 1 else m x
  have zero := ok bad
    (fun x out => ite_eq_right (fun (e : x = a) => out (e.symm ▸ inside)))
    (fun x seen => ite_eq_right (fun (e : x = a) => missed (e ▸ seen))) a inside
  simp [bad] at zero

theorem minimum_loads {xs : List Nat} {m : Bytes} (ok : FreshSuccess xs m) :
    10240 ≤ xs.length := by
  apply packed 3
  intro i lo hi
  apply necessary_read ok
  unfold Scanned representative gap
  repeat' first | split | omega

variable {b : ByteArray}

/-- Verification is exact even when residue is unrelated to the intended wipe. -/
theorem linked_scan_exact (h : check b) (m : Bytes) :
    (scan (memory m) (reads b)).equal = some true ↔ ∀ a, Scanned a → m a = 0 := by
  simp only [scan_bytes, scan_coverage h]

theorem linked_success (h : check b) (m : Bytes)
    (ok : (scan (memory m) (reads b)).equal = some true) :
    FreshSuccess (reads b) m ∧ scan (memory m) (reads b) = ⟨some true,10240⟩ := by
  constructor
  · intro residue _ agree a inside
    exact (agree a ((scan_coverage h a).mpr inside)).trans ((linked_scan_exact h m).mp ok a inside)
  · rw [scan_complete _ _ ok, (lengths h).2]

/-- Both counts are attained by the checked terminal plan. The store frame
and read replay obligations are included, not just the nominal list lengths. -/
theorem linked_attainment (h : check b) (m : Bytes) :
    (writes b).length = 10243 ∧
    (∀ a, ¬ Covers (writes b) a → wipe b m a = m a) ∧
    (∀ a, Written a → wipe b m a = 0) ∧
    FreshSuccess (reads b) (wipe b m) ∧
    scan (memory (wipe b m)) (reads b) = ⟨some true,10240⟩ := by
  refine ⟨(lengths h).1, ?_, ?_, linked_success h _ ?_⟩
  · intro a off
    rw [store_coverage h] at off
    simp only [exact h, off, ite_false]
  · intro a inside
    simp only [exact h, inside, ite_true]
  · rw [verified h]

end FormLang.Architecture.ServiceResidentWipe
