import FormLang.Stage2.Artifact
import FormLang.Stage2.HostPackingMeasure

/-! Byte-level model of `narrow`, `pack_data` and `compare` in
`bootstrap/files.form`. We assume unsigned 64-bit host cells, stable disjoint
buffers, and the indicated little-endian transfers for commands 5 and 6.
This is not a proof of the host machine code, process or syscall behavior. -/
namespace FormLang.Stage2.HostPacking
open Artifact (Bytes)
open Backend.Rv64 (le)

/-- The `width = 8` branch has no narrowing loop in the host. Its test here
only excludes naturals that cannot denote a host cell. The other branches
check the whole source against the literal inclusive maxima before packing. -/
private def narrow (width : Nat) (words : List Nat) : Bool :=
  if width = 8 then words.all (· < 2^64)
  else
    let q := if width = 1 then 255 else 4294967295
    words.all (· ≤ q)

private theorem narrow_exact {width : Nat} (hw : Width width) (words : List Nat) :
    narrow width words = true ↔ ∀ w ∈ words, w < 256^width := by
  rcases hw with rfl | rfl | rfl <;>
    simp [narrow, List.all_eq_true, ← Nat.lt_succ_iff]

/-- Pack precisely the selected source words. `measure` checks their span. -/
def pack (width : Nat) (words : List Nat) : Option Bytes :=
  if Width width ∧ narrow width words then some (words.flatMap (le · width)) else none

theorem pack_exact {width : Nat} {words : List Nat} {bytes : Bytes} :
    pack width words = some bytes ↔ Width width ∧ (∀ w ∈ words, w < 256^width) ∧
      bytes = words.flatMap (le · width) := by
  unfold pack
  split
  · rename_i ok
    exact ⟨fun eq => ⟨ok.1, (narrow_exact ok.1 _).mp ok.2, (Option.some.inj eq).symm⟩,
      fun h => congrArg some h.2.2.symm⟩
  · rename_i bad
    exact iff_of_false (by simp) (fun h => bad ⟨h.1, (narrow_exact h.1 _).mpr h.2.1⟩)

/-- One oversized word rejects the entire request, not just the suffix. -/
theorem pack_reject {width w : Nat} {words : List Nat} (mem : w ∈ words)
    (wide : 256^width ≤ w) : pack width words = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro _ ok
  exact Nat.not_lt_of_ge wide ((pack_exact.mp ok).2.1 w mem)

def pack32 (words : List Nat) : Option Bytes := pack 4 words

theorem pack32_exact (words : List Nat) : pack32 words = Artifact.packElf words := by
  apply Option.eq_of_eq_some
  intro bytes
  rw [pack32, pack_exact, Artifact.packElf_exact, and_iff_right (by decide : Width 4)]
  rfl

private theorem le_length (word width : Nat) : (le word width).length = width := by
  simp [le]

theorem pack_length {width : Nat} {words : List Nat} {bytes : Bytes}
    (ok : pack width words = some bytes) : bytes.length = width * words.length := by
  rw [(pack_exact.mp ok).2.2]
  clear ok
  induction words with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, le_length, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

/-- Decode the actual little-endian digits, not a hash or a byte-list comparison. -/
def value : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

theorem value_bound (bs : Bytes) : value bs < 256^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [value, List.length_cons, Nat.pow_succ']
    have := b.toNat_lt
    omega

private theorem le_succ (w n : Nat) : le w (n + 1) = (w % 256).toUInt8 :: le (w / 256) n := by
  have shift (i : Nat) : w >>> (8 * (i + 1)) = (w / 256) >>> (8 * i) := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [shift]

private theorem value_le (w width : Nat) : value (le w width) = w % 256^width := by
  induction width generalizing w with
  | zero => simp [le, value, Nat.mod_one]
  | succ n ih =>
    rw [le_succ, value, ih, Nat.pow_succ', Nat.mod_mul]
    simp

private theorem le_value (bs : Bytes) : le (value bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, le_succ, value, Nat.add_mul_div_left _ _ (by decide),
      Nat.add_mul_mod_self_left, Nat.div_eq_of_lt b.toNat_lt, Nat.zero_add,
      Nat.mod_eq_of_lt b.toNat_lt, ih]
    simp

/-- Command 6 applied to the count selected by `measure`. -/
def unpack (width : Nat) (bytes : Bytes) : Nat → List Nat
  | 0 => []
  | count + 1 => value (bytes.take width) :: unpack width (bytes.drop width) count

/-- Decoding recovers *every* original host word, without truncation. -/
theorem unpack_pack {width : Nat} {words : List Nat} {bytes : Bytes}
    (ok : pack width words = some bytes) : unpack width bytes words.length = words := by
  obtain ⟨_, fits, rfl⟩ := pack_exact.mp ok
  clear ok
  induction words with
  | nil => rfl
  | cons w ws ih =>
    rw [List.forall_mem_cons] at fits
    rw [List.length_cons, unpack, List.flatMap_cons, List.take_left' (le_length w width),
      List.drop_left' (le_length w width), value_le, Nat.mod_eq_of_lt fits.1, ih fits.2]

/-- Conversely, repacking an exact-width input preserves all of its bytes. -/
theorem pack_unpack {width count : Nat} {bytes : Bytes} (hw : Width width)
    (len : bytes.length = width * count) : pack width (unpack width bytes count) = some bytes := by
  induction count generalizing bytes with
  | zero =>
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at len
    simp [pack_exact, unpack, hw, len]
  | succ count ih =>
    rw [Nat.mul_succ] at len
    have head : (bytes.take width).length = width := List.length_take_of_le (by omega)
    have tail : (bytes.drop width).length = width * count := by rw [List.length_drop]; omega
    obtain ⟨_, fits, encoded⟩ := pack_exact.mp (ih tail)
    rw [pack_exact, unpack, List.forall_mem_cons, List.flatMap_cons, ← encoded]
    refine ⟨hw, ⟨?_, fits⟩, ?_⟩
    · simpa only [head] using value_bound (bytes.take width)
    · have read := le_value (bytes.take width)
      rw [head] at read
      rw [read, List.take_append_drop]

/-- The measured count on a successful input suffices to return every byte. -/
theorem unpack_measured {data width : Nat} {s : Span} {bytes : Bytes}
    (ok : measure data bytes.length width = some s) :
    pack width (unpack width bytes s.count) = some bytes := by
  obtain ⟨_, hw, _, _, _, whole, _⟩ := measure_exact.mp ok
  exact pack_unpack hw whole

/-- Both scratch windows have word `size / 8` cleared *before* transferring
the data. This is the part left over after the transfer, including all eight
zero bytes for an aligned or empty file. No later word is needed. -/
def pad (bytes : Bytes) : Bytes := bytes ++ List.replicate (8 - bytes.length % 8) 0

theorem pad_length (bytes : Bytes) : (pad bytes).length = 8 * (bytes.length / 8 + 1) := by
  rw [pad, List.length_append, List.length_replicate]
  omega

def block (bytes : Bytes) (p : Nat) : Bytes := ((pad bytes).drop (8 * p)).take 8

theorem block_length {bytes : Bytes} {p : Nat} (hp : p ≤ bytes.length / 8) :
    (block bytes p).length = 8 := by
  rw [block, List.length_take, List.length_drop, pad_length]
  omega

theorem final_block (bytes : Bytes) : block bytes (bytes.length / 8) =
    bytes.drop (8 * (bytes.length / 8)) ++ List.replicate (8 - bytes.length % 8) 0 := by
  rw [block, List.take_of_length_le (by rw [List.length_drop, pad_length]; omega),
    pad, List.drop_append_of_le_length (by omega)]

def paddedWord (bytes : Bytes) (p : Nat) : Nat := value (block bytes p)

theorem paddedWord_bound {bytes : Bytes} {p : Nat} (hp : p ≤ bytes.length / 8) :
    paddedWord bytes p < 2^64 := by
  have h := value_bound (block bytes p)
  rw [block_length hp] at h
  exact h

theorem paddedWord_aligned {bytes : Bytes} (aligned : bytes.length % 8 = 0) :
    paddedWord bytes (bytes.length / 8) = 0 := by
  rw [paddedWord, final_block, aligned, List.drop_eq_nil_of_le (by omega)]
  rfl

/-- Every byte can be recovered from its compared word, including a byte
in a partial last word. -/
private theorem padded_byte {bytes : Bytes} {i : Nat} (hi : i < bytes.length) :
    (le (paddedWord bytes (i / 8)) 8)[i % 8]? = some bytes[i] := by
  have h := le_value (block bytes (i / 8))
  rw [block_length (by omega)] at h
  rw [paddedWord, h, block, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    Nat.div_add_mod, pad, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

/-- Test word zero unconditionally, then advance while `p ≤ last`. -/
def compareThrough (a b : Bytes) (last : Nat) : Bool :=
  (List.range (last + 1)).all fun p => paddedWord a p == paddedWord b p

theorem compareThrough_exact {a b : Bytes} {last : Nat} :
    compareThrough a b last = true ↔ ∀ p ≤ last, paddedWord a p = paddedWord b p := by
  simp [compareThrough, List.all_eq_true, Nat.lt_succ_iff]

/-- The host checks the exact size and read count separately before entry. -/
def compare (a b : Bytes) : Bool := compareThrough a b (a.length / 8)

theorem compare_exact {a b : Bytes} (len : a.length = b.length) :
    compare a b = true ↔ a = b := by
  rw [compare, compareThrough_exact]
  constructor
  · intro same
    apply List.ext_getElem len
    intro i hi hj
    apply Option.some.inj
    rw [← padded_byte hi, ← padded_byte hj, same (i / 8) (by omega)]
  · rintro rfl p _
    rfl

/-- Join `measure`, the exact source span and `pack_data` to the loop using
the actual saved `last`. The readback count must have passed its own check. -/
theorem compare_packed {data size width : Nat} {s : Span} {words : List Nat} {a b : Bytes}
    (span : measure data size width = some s) (selected : words.length = s.count)
    (packed : pack width words = some a) (readback : b.length = size) :
    a.length = size ∧ (compareThrough a b s.last = true ↔ a = b) := by
  obtain ⟨_, _, _, _, _, bytes, last⟩ := measure_exact.mp span
  have len : a.length = size := by rw [pack_length packed, selected, ← bytes]
  refine ⟨len, ?_⟩
  rw [last, ← len]
  exact compare_exact (len.trans readback.symm)

end FormLang.Stage2.HostPacking
