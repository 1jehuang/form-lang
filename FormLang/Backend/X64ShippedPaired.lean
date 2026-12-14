import FormLang.Backend.X64ShippedAccept
import FormLang.Architecture.PairedImage

/-! Paired image admission for the embedded linked and staged images. These
checks concern the Lean terms, not the provenance of an external file or the
additional service checks. -/
namespace FormLang.Backend.X64ShippedPaired
open FormLang.Architecture FormLang.Backend.X64ShippedImage X64ShippedAccept
open PairedImage

/-- Read a complete block by skipping the irrelevant subtrees, rather than
restarting the search for each byte. -/
private def treeSlice : Tree → Nat → Nat → List UInt8
  | .leaf (.lit k x), a, n => ((digits k x).drop a).take n
  | .leaf (.run x k), a, n => List.replicate (min n (k - a)) (UInt8.ofNat x)
  | .node k l r, a, n =>
    if k ≤ a then treeSlice r (a - k) n
    else if n ≤ k - a then treeSlice l a n
    else treeSlice l a n ++ treeSlice r 0 (n - (k - a))

private theorem treeSlice_eq (t : Tree) (wf : t.wf = true) (a n : Nat) :
    treeSlice t a n = (t.toList.drop a).take n := by
  induction t generalizing a n with
  | leaf s => cases s <;> simp [treeSlice, Tree.toList, Seg.bytes]
  | node k l r ihl ihr =>
    simp only [Tree.wf, Bool.and_eq_true, beq_iff_eq] at wf
    obtain ⟨⟨rfl, hl⟩, hr⟩ := wf
    rw [treeSlice, Tree.toList, List.drop_append, List.take_append, List.length_drop, Tree.len_toList]
    split
    · rename_i h
      rw [List.drop_eq_nil_of_le (by rw [Tree.len_toList]; exact h), Nat.sub_eq_zero_of_le h]
      simp [ihr hr]
    · rename_i h
      rw [Nat.sub_eq_zero_of_le (by omega : a ≤ l.len)]
      split
      · rename_i h'
        simp [ihl hl, Nat.sub_eq_zero_of_le h']
      · rw [ihl hl, ihr hr]

private def blockCert (t : Tree) (p : Block) : Bool :=
  match p.2 with
  | .error _ => false
  | .ok bs => bs.size != 0 && treeSlice t p.1 bs.size == bs.data.toList

private theorem block_sound {b : ByteArray} (v : View b) (p : Block)
    (h : blockCert v.tree p = true) : matchesBlock b p = true := by
  rcases p with ⟨a, _ | bs⟩
  · contradiction
  simp only [blockCert, Bool.and_eq_true, beq_iff_eq] at h
  simp only [matchesBlock, Bool.and_eq_true, beq_iff_eq, v.extract, Nat.add_sub_cancel_left]
  have eq : sliceG v.tree.get? a bs.size = treeSlice v.tree a bs.size := by
    rw [treeSlice_eq _ v.wf, sliceG_eq _ _ (v.tree.get?_eq v.wf)]
  exact ⟨h.1, by rw [eq, h.2, Array.toArray_toList]⟩

private theorem paired {b : ByteArray} (v : View b) (pages : Sys.KBootPages.accept b = true)
    (boot : BootPair.check b = true)
    (gen : generated.all (blockCert v.tree) = true)
    (asm : fixed.all (blockCert v.tree) = true) : accept b = true := by
  have all : blocks.all (blockCert v.tree) = true := by simp [blocks, gen, asm]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨pages, boot⟩,
    List.all_eq_true.mpr fun p hp => block_sound v p (List.all_eq_true.mp all p hp)⟩

/- Evaluate one role at a time to bound peak kernel memory. Checking both
images together shares the reduction of the certified compiler output.
This finite comparison intentionally reduces `PairedProcedures.expected`
for all nine roles, including lowering and encoding the accounting routines. -/
private theorem generated_both :
    generated.all (blockCert shippedTree) = true ∧
    generated.all (blockCert stagedTree) = true := by
  have roles (r : PairedProcedures.Role) :
      let p := (PairedProcedures.offset r, PairedProcedures.expected r)
      (blockCert shippedTree p && blockCert stagedTree p) = true := by
    cases r with
    | account i op => cases i <;> cases op <;> decide +kernel
    | _ => decide +kernel
  simp only [generated, List.all_map, List.all_eq_true, Function.comp_apply]
  exact ⟨fun r _ => (Bool.and_eq_true_iff.mp (roles r)).1,
         fun r _ => (Bool.and_eq_true_iff.mp (roles r)).2⟩

theorem shipped_paired : PairedImage.accept shipped = true := by
  apply paired shippedView shipped_pages _ generated_both.1
  · decide +kernel
  · simp only [BootPair.check, BootPair.initialWord, shippedView.le]
    decide +kernel

theorem staged_paired : PairedImage.accept staged = true := by
  apply paired stagedView staged_pages _ generated_both.2
  · decide +kernel
  · simp only [BootPair.check, BootPair.initialWord, stagedView.le]
    decide +kernel

end FormLang.Backend.X64ShippedPaired
