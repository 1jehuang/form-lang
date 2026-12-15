import FormLang.Stage2.HostPathScan
import FormLang.Stage2.HostFile

/-! `stage_name` through `pack_stage` in `bootstrap/files.form`. The input
is the sequence of bytes actually returned by getrandom. A full response
contains 16 bytes, with no assumption of entropy, uniqueness or freshness.
Existence of a different name does not imply absence from the directory. -/
namespace FormLang.Stage2.HostPath
open Artifact (Bytes codes)

/-- `quotient`: repeated subtraction with the high nibble in `left`. -/
private def quotient (ch left : Nat) : Nat × Nat :=
  if ch < 16 then (left, ch) else quotient (ch - 16) (left + 1)
termination_by ch
decreasing_by omega

private theorem quotient_exact (ch left : Nat) :
    quotient ch left = (left + ch / 16, ch % 16) := by
  rw [quotient]
  split
  · rename_i small
    rw [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, Nat.add_zero]
  · rw [quotient_exact]; congr 1 <;> omega
termination_by ch
decreasing_by omega

private def digit (n : Nat) := (if n < 10 then n else n + 39) + 48

private def digits (ch : Nat) : List Nat :=
  let qr := quotient ch 0
  [digit qr.1, digit qr.2]

/-- The 16 unpacked words at 55100 feed two successive output cells each. -/
def hexWords (random : Bytes) : List Nat := (HostPacking.unpack 1 random 16).flatMap digits

private def ascii (n : Nat) := (if n < 10 then 48 + n else 87 + n).toUInt8

/-- Exactly two lowercase digits per byte, high digit first. -/
def hex (random : Bytes) : Bytes :=
  random.flatMap fun b => [ascii (b.toNat / 16), ascii (b.toNat % 16)]

def LowerHex (b : UInt8) : Prop :=
  (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 102)

private def nibble (b : UInt8) := if b.toNat < 58 then b.toNat - 48 else b.toNat - 87

private theorem digit_exact {n : Nat} (h : n < 16) :
    (ascii n).toNat = digit n ∧ LowerHex (ascii n) ∧ nibble (ascii n) = n := by
  have fit : (if n < 10 then 48 + n else 87 + n) < UInt8.size := by
    change _ < 256
    split <;> omega
  unfold LowerHex nibble ascii digit
  rw [UInt8.toNat_ofNat_of_lt' fit]
  split <;> split <;> omega

/-- Left inverse on the output of `hex`, not a validator of arbitrary input. -/
def unhex : Bytes → Bytes
  | a :: b :: bs => (16 * nibble a + nibble b).toUInt8 :: unhex bs
  | _ => []

private theorem hex_spec (bs : Bytes) :
    (codes bs).flatMap digits = codes (hex bs) ∧ (hex bs).length = 2 * bs.length ∧
    (∀ b ∈ hex bs, LowerHex b) ∧ unhex (hex bs) = bs := by
  induction bs with
  | nil => exact ⟨rfl, rfl, by simp [hex], rfl⟩
  | cons b bs ih =>
    have small := b.toNat_lt
    have hi := digit_exact (n := b.toNat / 16) (by omega)
    have lo := digit_exact (n := b.toNat % 16) (by omega)
    change digits b.toNat ++ (codes bs).flatMap digits =
        codes (ascii (b.toNat / 16) :: ascii (b.toNat % 16) :: hex bs) ∧ _
    have step : hex (b :: bs) = ascii (b.toNat / 16) :: ascii (b.toNat % 16) :: hex bs := rfl
    rw [step, digits, quotient_exact, Nat.zero_add, ih.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [codes, List.map_cons, hi.1, lo.1]; rfl
    · rw [List.length_cons, List.length_cons, List.length_cons, ih.2.1]; omega
    · rw [List.forall_mem_cons, List.forall_mem_cons]
      exact ⟨hi.2.1, lo.2.1, ih.2.2.1⟩
    · rw [unhex, hi.2.2, lo.2.2, Nat.div_add_mod, ih.2.2.2]
      simp

/-- All 128 bits are recoverable, including leading zero bytes. -/
theorem hex_exact {random : Bytes} (full : random.length = 16) :
    hexWords random = codes (hex random) ∧ (hex random).length = 32 ∧
    (∀ b ∈ hex random, LowerHex b) ∧ unhex (hex random) = random := by
  obtain ⟨words, len, rest⟩ := hex_spec random
  rw [hexWords, ← full, unpack_codes]
  exact ⟨words, by rw [len, full], rest⟩

/-- Lossless keys for the existing `HostFile` interface. Never decode UTF-8
or normalize the byte string. -/
def key (bs : Bytes) : List Char := bs.map Char.ofUInt8

theorem key_bytes (bs : Bytes) : (key bs).map Char.toUInt8 = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change b.toUInt32.toUInt8 :: (key bs).map Char.toUInt8 = _
    rw [UInt8.toUInt8_toUInt32, ih]

theorem key_eq {a b : Bytes} : key a = key b ↔ a = b := by
  constructor
  · intro h; rw [← key_bytes a, h, key_bytes]
  · exact congrArg key

private def stem : Bytes := [97, 114, 116, 105, 102, 97, 99, 116, 45]

def stageName (name random : Bytes) : Bytes :=
  (if name.head? = some 46 then stem else 46 :: stem) ++ hex random

theorem key_stageName (name random : Bytes) :
    key (stageName name random) = HostFile.sibling (key name) (key (hex random)) := by
  have dot : (key name).head? = some '.' ↔ name.head? = some 46 := by
    cases name with
    | nil => simp [key]
    | cons b bs =>
      change some (Char.ofUInt8 b) = some (Char.ofUInt8 46) ↔ some b = some 46
      simpa only [key, List.map_cons, List.map_nil, List.cons.injEq, and_true,
        Option.some.injEq] using (key_eq (a := [b]) (b := [46]))
  simp only [HostFile.sibling, dot]
  rw [stageName, key, List.map_append]
  split <;> rfl

/-- Distinct from the destination even if the destination is absent or
itself has a generated-looking name. -/
theorem stageName_ne (name random : Bytes) : stageName name random ≠ name := by
  intro eq
  have ne : HostFile.sibling (key name) (key (hex random)) ≠ key name :=
    NativeFileProtocol.sibling_ne _ _
  exact ne ((key_stageName name random).symm.trans (congrArg key eq))

theorem stageName_inj {name a b : Bytes} : stageName name a = stageName name b ↔ a = b := by
  constructor
  · intro eq
    have h := congrArg unhex (List.append_cancel_left eq)
    rwa [(hex_spec a).2.2.2, (hex_spec b).2.2.2] at h
  · exact congrArg (stageName name)

theorem stageName_safe (name : Bytes) {random : Bytes} (full : random.length = 16) :
    (stageName name random).length = (if name.head? = some 46 then 41 else 42) ∧
    0 ∉ stageName name random ∧ 47 ∉ stageName name random ∧ stageName name random ≠ name := by
  obtain ⟨_, len, digits, _⟩ := hex_exact full
  have noZero : 0 ∉ hex random := fun h => (by unfold LowerHex; decide : ¬LowerHex 0) (digits 0 h)
  have noSlash : 47 ∉ hex random := fun h => (by unfold LowerHex; decide : ¬LowerHex 47) (digits 47 h)
  refine ⟨?_, ?_, ?_, stageName_ne _ _⟩
  · rw [stageName, List.length_append, len]; split <;> rfl
  · rw [stageName, List.mem_append, not_or]
    exact ⟨by split <;> decide, noZero⟩
  · rw [stageName, List.mem_append, not_or]
    exact ⟨by split <;> decide, noSlash⟩

/-- The copied literal includes the leading dot. `p` skips it precisely
when the *original* first basename word is 46. The NUL is written at `q`. -/
def stageWords (m : Memory) (path : Nat) (s : Parts) (random : Bytes) : List Nat :=
  let buf := [46, 97, 114, 116, 105, 102, 97, 99, 116, 45] ++ hexWords random ++ [0]
  let p := if m (path + s.dir.length) = 46 then 56001 else 56000
  let q := 56010 + 2 * 16
  (buf.drop (p - 56000)).take (q - p + 1)

private theorem first_dot {m p bs} (words : Through m p bs) :
    m p = 46 ↔ bs.head? = some 46 := by
  cases bs with
  | nil => rw [Through] at words; simp [words]
  | cons b bs =>
    rw [Through] at words
    rw [words.1, List.head?_cons, Option.some.injEq]
    exact UInt8.toNat_inj (b := 46)

theorem pack_stage {m path mode s random} (ok : Valid m path mode s)
    (full : random.length = 16) :
    HostPacking.pack 1 (stageWords m path s random) = some (stageName s.name random ++ [0]) := by
  have base : Through m (path + s.dir.length) s.name := Through.suffix ok.words
  have digits := hex_exact full
  suffices stageWords m path s random = codes (stageName s.name random ++ [0]) by
    rw [this, pack_codes]
  simp only [stageWords, first_dot base, digits.1, stageName, codes, List.map_append]
  rw [List.take_of_length_le]
  · split <;> rfl
  · rw [List.length_drop, List.length_append, List.length_append, List.length_map, digits.2.1]
    split <;> decide

end FormLang.Stage2.HostPath
