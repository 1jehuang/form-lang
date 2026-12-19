import FormLang.Backend.X64Enc

namespace FormLang.Machine.ObjectElf
open FormLang.Backend

private def word64 (a : Array UInt8) (off : Nat) : Nat :=
  (List.range 8).foldr (fun i n => (a[off + i]?.getD 0).toNat + 256 * n) 0

/-- ELF64 e_shoff, then section 1's sh_size. Missing bytes cannot pass
    the final canonical comparison, including all padding and metadata. -/
private def textSize (obj : ByteArray) : Nat :=
  word64 obj.data (word64 obj.data 40 + 64 + 32)

def read (sym : String) (obj : ByteArray) : Option (Array UInt8) :=
  let n := textSize obj
  if n ≤ 1500000 ∧ 64 + n ≤ obj.data.size then
    let text := obj.data.extract 64 (64 + n)
    if obj.data == (X64.elfObj sym ⟨text⟩).data then some text else none
  else none

private theorem spec {sym obj text} (h : read sym obj = some text) :
    obj = X64.elfObj sym ⟨text⟩ ∧ text.size ≤ 1500000 ∧
    64 + text.size ≤ obj.data.size ∧ text = obj.data.extract 64 (64 + text.size) := by
  unfold read at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i bounds
  split at h <;> try contradiction
  rename_i eq
  rw [← Option.some.inj h]
  have sz : (obj.data.extract 64 (64 + textSize obj)).size = textSize obj := by
    rw [Array.size_extract, Nat.min_eq_left bounds.2]; omega
  rw [sz]
  refine ⟨?_, bounds.1, bounds.2, rfl⟩
  exact congrArg ByteArray.mk (eq_of_beq eq)

theorem exact_file {sym obj text} (h : read sym obj = some text) :
    obj = FormLang.Backend.X64.elfObj sym ⟨text⟩ := (spec h).1

theorem actual_bytes {sym obj text} (h : read sym obj = some text) :
    text.size ≤ 1500000 ∧ 64 + text.size ≤ obj.data.size ∧
    text = obj.data.extract 64 (64 + text.size) := (spec h).2

end FormLang.Machine.ObjectElf
