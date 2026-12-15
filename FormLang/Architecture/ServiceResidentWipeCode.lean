import FormLang.Sys.KBootPages

/-! The post-return branch and the two terminal entries of the resident ELF.
The offsets are in the first and third PT_LOADs at 0x100000 and 0x11e000.
`check` pins the entire instruction templates, not the ELF layout, loader,
controller return value or runtime code integrity. Decode the operands of
these fixed forms only. There is no CALL, RET, PUSH, POP or RSP-relative
access between either terminal entry and the final HLT loop. -/
namespace FormLang.Architecture.ServiceResidentWipe
open Sys.KBootPages (le)

def routeBytes : ByteArray := ⟨#[
  0x83,0xf8,1, 0x0f,0x85,0x46,2,0,0, 0xe9,0x4b,2,0,0]⟩

def entryBytes : ByteArray := ⟨#[
  0xbb,0x11,0,0,0, 0xe9,0xcd,0xd9,1,0,
  0xbb,0x10,0,0,0, 0xe9,0xc3,0xd9,1,0]⟩

def wipeBytes : ByteArray := ⟨#[
  0xfa,0xfc,0x31,0xc0,
  0x48,0xc7,4,0x25,0x28,0x11,0x10,0,0,0,0,0,
  0x48,0xc7,4,0x25,0x30,0x11,0x10,0,0,0,0,0,
  0x48,0xc7,4,0x25,0xc4,0x10,0x10,0,0,0,0,0,
  0xbf,0,0,0x60,0, 0xb9,0,2,0,0,    0xf3,0x48,0xab,
  0xbf,0,0x70,0x10,0, 0xb9,0,0x0c,0,0, 0xf3,0x48,0xab,
  0xbf,0,0x10,0x11,0, 0xb9,0,0x1a,0,0, 0xf3,0x48,0xab,
  0xbf,0,0,0x60,0, 0xb9,0,2,0,0,    0xf3,0x48,0xaf,0x75,0x20,
  0xbf,0,0x70,0x10,0, 0xb9,0,0x0c,0,0, 0xf3,0x48,0xaf,0x75,0x11,
  0xbf,0,0x10,0x11,0, 0xb9,0,0x1a,0,0, 0xf3,0x48,0xaf,0x75,2,
  0xeb,5, 0xbb,0x12,0,0,0,
  0x89,0xd8, 0xbc,0x20,0xb0,0x11,0,
  0x31,0xc9,0x31,0xd2,0x31,0xdb,0x31,0xed,0x31,0xf6,0x31,0xff,
  0x45,0x31,0xc0,0x45,0x31,0xc9,0x45,0x31,0xd2,0x45,0x31,0xdb,
  0x45,0x31,0xe4,0x45,0x31,0xed,0x45,0x31,0xf6,0x45,0x31,0xff,
  0xe7,0xf4,0xf4,0xeb,0xfd]⟩

def check (b : ByteArray) : Bool :=
  b.extract 0x13da 0x13e8 == routeBytes && b.extract 0x1629 0x163d == entryBytes &&
  b.extract 0x18000 0x180b3 == wipeBytes

variable {b : ByteArray}

theorem checked (h : check b) : b.extract 0x13da 0x13e8 = routeBytes ∧
    b.extract 0x1629 0x163d = entryBytes ∧ b.extract 0x18000 0x180b3 = wipeBytes := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

/-- All forward displacements here are positive. The final `EB FD` returns
from the end of the short jump to HLT, not back to OUT or the controller. -/
theorem linked (h : check b) :
    let r := b.extract 0x13da 0x13e8
    let e := b.extract 0x1629 0x163d
    let c := b.extract 0x18000 0x180b3
    0x1003e3 + le r 5 4 = 0x100629 ∧ 0x1003e8 + le r 10 4 = 0x100633 ∧
    0x100633 + le e 6 4 = 0x11e000 ∧ 0x10063d + le e 16 4 = 0x11e000 ∧
    0x11e05e + le c 0x5d 1 = 0x11e07e ∧ 0x11e06d + le c 0x6c 1 = 0x11e07e ∧
    0x11e07c + le c 0x7b 1 = 0x11e07e ∧ 0x11e07e + le c 0x7d 1 = 0x11e083 ∧
    0x11e0b3 + le c 0xb2 1 - 256 = 0x11e0b0 ∧
    le c 0x0c 4 = 0 ∧ le c 0x18 4 = 0 ∧ le c 0x24 4 = 0 := by
  obtain ⟨r,e,c⟩ := checked h
  rw [r,e,c]
  decide +kernel

/-- A single forward qword run. Scalar MOVs are runs of length one and
need not be aligned (in particular TSS.RSP0 is at offset four). -/
structure Span where
  base : Nat
  count : Nat
  deriving DecidableEq

structure Plan where
  expected : Nat
  failed : Nat
  clean : Nat
  mismatch : Nat
  stores : List Span
  scans : List Span
  top : Nat
  clear : List Nat
  port : Nat
  deriving DecidableEq

private def rep (c : ByteArray) (i : Nat) : Span := ⟨le c (i+1) 4, le c (i+6) 4⟩

private def storeRuns (c : ByteArray) : List Span :=
  [⟨le c 8 4,1⟩, ⟨le c 0x14 4,1⟩, ⟨le c 0x20 4,1⟩, rep c 0x28, rep c 0x35, rep c 0x42]

private def zeroRegs (c : ByteArray) : List Nat :=
  ([0x8b,0x8d,0x8f,0x91,0x93,0x95].map fun i => le c i 1 % 8) ++
    ([0x98,0x9b,0x9e,0xa1,0xa4,0xa7,0xaa,0xad].map fun i => 8 + le c i 1 % 8)

private theorem zeroRegs_eq : zeroRegs wipeBytes = [1,2,3,5,6,7,8,9,10,11,12,13,14,15] := by
  decide +kernel

/-- Absolute MOV targets, independent EDI/ECX pairs for each REP, and
register numbers from the low three ModRM bits of the XORs (REX.B for
r8d..r15d). The immediate statuses and stack top are 32-bit writes. -/
def decode (b : ByteArray) : Plan :=
  let r := b.extract 0x13da 0x13e8
  let e := b.extract 0x1629 0x163d
  let c := b.extract 0x18000 0x180b3
  ⟨le r 2 1, le e 1 4, le e 11 4, le c 0x7f 4,
   storeRuns c, [rep c 0x4f, rep c 0x5e, rep c 0x6d], le c 0x86 4,
   zeroRegs c, le c 0xaf 1⟩

def ranges : List Span := [⟨0x600000,512⟩, ⟨0x107000,3072⟩, ⟨0x111000,6656⟩]

def resident : Plan :=
  ⟨1,0x11,0x10,0x12,⟨0x101128,1⟩ :: ⟨0x101130,1⟩ :: ⟨0x1010c4,1⟩ :: ranges,
   ranges,0x11b020,[1,2,3,5,6,7,8,9,10,11,12,13,14,15],0xf4⟩

private theorem storeRuns_eq : storeRuns wipeBytes = resident.stores := by decide +kernel

theorem decoded (h : check b) : decode b = resident := by
  obtain ⟨r,e,c⟩ := checked h
  simp only [decode,r,e,c,storeRuns_eq,zeroRegs_eq]
  decide +kernel

end FormLang.Architecture.ServiceResidentWipe
