import FormLang.Backend.X64Scrub
import FormLang.Backend.X64Enc

/-! Exact long-mode text of `form_reset` in the paired ELF32 boot container.
`scripts/kreset/linked.py` checks file/segment placement and submits the extracted bytes to Lean.
The decoder and execution semantics are those of X64Enc and X64Scrub. -/
namespace FormLang.Backend.X64.Scrub

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def resetBytes : List UInt8 := [
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57,
  0x49, 0xbf, 0, 0, 0, 0, 0, 0, 0, 0,
  0x48, 0xb8, 1, 0, 0, 0, 0, 0, 0, 0,
  0x49, 0xba, 0, 0, 0, 0, 0, 0, 0, 0,
  0x4e, 0x8d, 0x1c, 0x16, 0x4a, 0x8d, 0x1c, 0x17,
  0x4d, 0x85, 0xdb, 0x0f, 0x84, 0x20, 0, 0, 0,
  0x4d, 0x8d, 0x34, 0xdf, 0x4d, 0x89, 0x16, 0x48, 0x8d, 0x1c, 0x03,
  0x4d, 0x89, 0xde, 0x45, 0x31, 0xed, 0x49, 0x29, 0xc6,
  0x4d, 0x0f, 0x42, 0xf5, 0x4d, 0x89, 0xf3, 0xe9, 0xd7, 0xff, 0xff, 0xff,
  0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

theorem reset_encoded : encFrom reset 0 reset = .ok resetBytes := by rfl

theorem reset_encodeAll : encodeAll reset = .ok ⟨resetBytes.toArray⟩ := by
  unfold encodeAll
  rw [reset_encoded]
  rfl

/-- Every instruction start, including the six pops and terminal RET. -/
theorem reset_decoded : resetBytes.length = 100 ∧ reset.length = 29 ∧
    bpos reset reset.length = 100 ∧ ∀ k (hk : k < reset.length),
      dec ((bytesOf resetBytes).drop (bpos reset k)) =
        some (withRel (relAt reset k reset[k]) reset[k], blen reset[k]) ∧
      brOk reset k reset[k] = true := by
  obtain ⟨size, decoded⟩ := object_decodes native_lowers reset_encoded
  exact ⟨rfl, rfl, size.symm, decoded⟩

/-- The two signed byte displacements land at the first pop and loop test. -/
theorem reset_branches :
    dec ((bytesOf resetBytes).drop 51) = some (.jz 32, 6) ∧
    (51 + 6 + 32 : Int) = bpos reset 22 ∧
    dec ((bytesOf resetBytes).drop 84) = some (.jmp (-41), 5) ∧
    (84 + 5 - 41 : Int) = bpos reset 11 ∧ bpos reset 28 = 99 := by decide

/-- Decode in place, not just in an isolated buffer ending at RET. -/
theorem linked_decode (pre post : List UInt8) (k : Nat) (hk : k < reset.length) :
    dec ((bytesOf (pre ++ resetBytes ++ post)).drop (pre.length + bpos reset k)) =
      some (withRel (relAt reset k reset[k]) reset[k], blen reset[k]) := by
  obtain ⟨_, bs, tail, cut, encI⟩ := (encFrom_spec _ _ _ _ reset_encoded).2 k hk
  rw [Nat.zero_add] at encI
  have bound : bpos reset k ≤ resetBytes.length := by
    rw [reset_decoded.1, ← reset_decoded.2.2.1]
    unfold bpos
    simp only [List.take_length]
    conv => rhs; rw [← List.take_append_drop k reset, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  unfold bytesOf
  rw [← List.map_drop, List.append_assoc, ← List.drop_drop, List.drop_left,
    List.drop_append_of_le_length bound, bpos, cut, List.append_assoc, List.map_append,
    enc_dec (fnCode_xok native_lowers _ (List.getElem_mem hk)) encI, enc_len encI]

end FormLang.Backend.X64.Scrub
