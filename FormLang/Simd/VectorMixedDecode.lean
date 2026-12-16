import FormLang.Simd.VectorMixedMachine

/-!
# Disjoint decoding and fetch of retained scalar chunks

The forward patch decoder recognizes a few additional I/V/CSR forms before
falling back to `NativeDecode`. No scalar encoding is shadowed, including
a BEQ with a negative displacement. A rounded high immediate in a literal
is read back in the backend's signed canonical form.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch Backend.Rv64 Stage2

private theorem shift_low (x n k : Nat) (h : k ≤ n) : x <<< n % 2^k = 0 := by
  rw [Nat.shiftLeft_eq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_left _ _))

private def opcode : RInstr → Nat
  | .addi .. | .slli .. => 19
  | .addiw .. => 27
  | .lui .. => 55
  | .add .. | .sub .. | .sltu .. | .and .. => 51
  | .ld .. => 3
  | .sd .. => 35
  | .beq .. => 99
  | .j .. => 111
  | .sfence | .ecall => 115

private theorem scalar_opcode (i : RInstr) : i.encode % 128 = opcode i := by
  change i.encode % 2^7 = _
  cases i <;> simp (disch := decide) only [RInstr.encode, addi, addiw, slli, lui,
    Backend.Rv64.add, Backend.Rv64.sub, sltu, Backend.Rv64.and, ld, sd, beq, jal,
    iType, rType, sType, bType, jType, Nat.or_mod_two_pow, shift_low, Nat.zero_or] <;> rfl

private theorem beq_fn (a b : Nat) (d : Int) : (RInstr.beq a b d).encode / 4096 % 8 = 0 := by
  have high (x k : Nat) (h : 15 ≤ k) : (x <<< k >>> 12) % 2^3 = 0 := by
    have := shift_low x k 15 h
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have low (x m k : Nat) (h : m * 2^k < 4096) : (x &&& m) <<< k >>> 12 = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ Nat.and_le_right) h)
  change (RInstr.beq a b d).encode / 2^12 % 2^3 = 0
  rw [← Nat.shiftRight_eq_div_pow]
  simp (disch := decide) only [RInstr.encode, beq, bType, Nat.shiftRight_or_distrib, low,
    Nat.or_mod_two_pow, high, Nat.zero_or]
  rfl

private theorem ordinary (i : RInstr) (w : Nat) (word : i.encode = w) :
    w % 128 ≠ 0x57 ∧ ¬ (w % 128 = 7 ∨ w % 128 = 0x27) ∧
    ¬ (w % 128 = 0x63 ∧ 6 ≤ w / 4096 % 8) ∧
    ¬ (w % 128 = 0x73 ∧ w / 1048576 = 0x100 ∧ w / 4096 % 8 = 2 ∧ w / 128 % 32 = 0) ∧
    w ≠ 0x00100073 := by
  have opc : w % 128 = opcode i := word ▸ scalar_opcode i
  by_cases sys : opcode i = 115
  · cases i <;> simp [opcode] at sys <;> subst w <;> decide
  have nz : w ≠ 0x00100073 := by omega
  refine ⟨?_, ?_, ?_, by omega, nz⟩
  · rw [opc]; cases i <;> simp [opcode]
  · rw [opc]; cases i <;> simp [opcode]
  · rw [opc, ← word]
    cases i <;> simp [opcode, beq_fn]

theorem decode_native {w : Nat} {i : RInstr} (bound : w < 2^32)
    (hit : NativeDecode.decode w = some i) : VectorPatch.decode w = some (.rv i) := by
  have same : i.encode = w := by
    simp only [NativeDecode.decode] at hit
    split at hit
    · cases hit; assumption
    contradiction
  obtain ⟨a, b, c, d, f⟩ := ordinary i w same
  simp only [VectorPatch.decode, bound, a, b, c, d, f, ite_true, ite_false, hit, Option.map_some]

/-- Every instruction in the sequence is fetched from this single payload,
relative to `pc`. No condition is placed on the code before or after it. -/
def Span (code : List Nat) (pc : Nat) (xs : List RInstr) : Prop :=
  ∀ k op, xs[k]? = some op → fetch code (pc+k) = some (.rv (NativeDecode.canonical op))

variable {p : List Row} {i : Nat} {raw code : List Nat} {op : RInstr} {xs : List RInstr}

theorem Span.head (h : Span code i (op :: xs)) :
    fetch code i = some (.rv (NativeDecode.canonical op)) := h 0 op rfl

theorem Span.tail (h : Span code i (op :: xs)) : Span code (i+1) xs := by
  intro k r read
  rw [show i+1+k = i+(k+1) by omega]
  exact h (k+1) r read

theorem scalar_chunk (payload : ScalarPayload p raw) {ins : Isa.Instr}
    (src : p[i]? = some (.scalar ins)) :
    ∃ chunk, lowerI (reserve p) (oldPC p i) ins = .ok chunk ∧
      Span (patched p raw) (offset p i) chunk := by
  obtain ⟨program, lowered, rfl⟩ := payload.lowered
  obtain ⟨lt, hit⟩ := List.getElem?_eq_some_iff.mp (reserve_scalar src)
  obtain ⟨chunk, pre, post, ok, layout, len⟩ := (lowerFrom_layout _ _ _ _ lowered).1 _ lt
  rw [Nat.zero_add, hit] at ok
  change pre.length = start (reserve p) (oldPC p i) at len
  rw [start_reserve] at len
  refine ⟨chunk, ok, fun k r read => ?_⟩
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have slot : program[offset p i + k]? = some r := by
    rw [layout, List.append_assoc, ← len, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left inside, read]
  have mem := List.mem_iff_getElem?.mpr ⟨_, slot⟩
  rw [fetch, patched_scalar _ src (by rwa [← lowerI_len ok]), List.getElem?_map, slot,
    Option.map_some, Option.bind_some]
  exact decode_native (NativeWordBounds.lowerA_bound lowered _ mem)
    (NativeDecode.lowerA_decode lowered _ mem)

theorem terminal (payload : ScalarPayload p raw) :
    fetch (patched p raw) (offset p p.length) = some (.rv .ecall) := by
  rw [fetch, payload.terminal.2]; rfl

end FormLang.Simd.VectorMixed
