import FormLang.Stage2.HostedFileContract
import FormLang.Stage2.HostPortAction

/-! Interpret a physical transfer patch as a hosted word update. The
layout may scatter words. No destination bytes are assumed to be zero,
and the patch itself remains a premise about the machine execution. -/
namespace FormLang.Stage2.HostPort.Pack
open Artifact (Bytes)
open Backend.X64 (XSt cell)
open HostedFile (Mem place place_frame putBytes octets octets_length)
open LinuxPack (Patch Holds wire wire_length ramWords holds_ramWords addr_cell unpack_length)
open LinuxPort (addr)
open LinuxSeed (hostWords)

variable {p : LinuxPack.Layout} {x y : XSt} {m : Mem} {dst n : Nat}
  {ws : List Nat} {bs : Bytes}

/-- A full-word patch determines the destination values, and layout
injectivity keeps every other host word outside the physical footprint. -/
theorem patch_words
    (pre : ∀ i, i < hostWords → x.m.mem (p.phys (addr i)) = m i)
    (bound : Bounded m) (limit : dst + ws.length ≤ hostWords)
    (fits : ∀ v ∈ ws, v < 2^64) (patch : Patch p x y (addr dst) (wire 8 ws)) :
    ∀ i, i < hostWords → y.m.mem (p.phys (addr i)) = place m dst ws i := by
  have copied : ramWords p y dst ws.length = ws := by
    apply patch.words rfl fits
    intro j hj
    have h : dst + j < hostWords := by omega
    rw [pre _ h]
    exact bound _ h
  intro i hi
  by_cases inside : dst ≤ i ∧ i < dst + ws.length
  · rw [← copied]
    simp [place, ramWords, inside, Nat.add_sub_of_le inside.1]
  · rw [place_frame (by omega), ← pre i hi]
    apply patch.frame
    intro b lo hi eq
    rw [wire_length] at hi
    rw [← addr_cell i] at eq
    have same := p.distinct eq
    rw [addr_cell, cell] at same
    unfold addr at lo hi same
    omega

/-- Extend the physical patch to a whole number of words using the
untouched bytes from the old destination, including any partial tail. -/
private theorem complete_patch
    (pre : ∀ i, i < hostWords → x.m.mem (p.phys (addr i)) = m i)
    (limit : dst + n ≤ hostWords) (room : bs.length ≤ 8*n)
    (patch : Patch p x y (addr dst) bs) :
    Patch p x y (addr dst) (bs ++ (octets m dst n).drop bs.length) := by
  have words : ramWords p x dst n = HostPath.cells m dst n := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact pre _ (by omega)
  have old : Holds p x (addr dst) (octets m dst n) := by
    rw [octets, ← words]
    exact holds_ramWords p x dst n
  rw [← List.take_append_drop bs.length (octets m dst n), Holds.append,
    List.length_take_of_le (by rw [octets_length]; exact room)] at old
  exact patch.append ⟨patch.keeps old.2 (.inr (Nat.le_refl _)),
    fun _ _ => rfl, fun _ _ => rfl, fun _ => id⟩

/-- Even an unaligned end preserves exactly the high bytes specified by
`putBytes`. An empty patch requires no word at the destination. -/
theorem patch_bytes
    (pre : ∀ i, i < hostWords → x.m.mem (p.phys (addr i)) = m i)
    (bound : Bounded m) (limit : dst + (bs.length+7)/8 ≤ hostWords)
    (patch : Patch p x y (addr dst) bs) :
    ∀ i, i < hostWords → y.m.mem (p.phys (addr i)) = putBytes m dst bs i := by
  let n := (bs.length+7)/8
  have room : bs.length ≤ 8*n := by unfold n; omega
  have whole := complete_patch pre limit room patch
  have len : (bs ++ (octets m dst n).drop bs.length).length = 8*n := by
    rw [List.length_append, List.length_drop, octets_length, Nat.add_sub_of_le room]
  obtain ⟨_, fits, bytes⟩ := HostPacking.pack_exact.mp (HostPacking.pack_unpack (by decide) len)
  rw [bytes] at whole
  exact patch_words pre bound (by rw [unpack_length]; exact limit) fits whole

end FormLang.Stage2.HostPort.Pack
