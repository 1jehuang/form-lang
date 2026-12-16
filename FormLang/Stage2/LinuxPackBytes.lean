import FormLang.Stage2.LinuxSeedSource

/-! Decode the command-5/6 fragment and the common rejection stub *from
file bytes*. The slice starts at the dispatch CALL target and ends after
`done: ret`, before the log routine. `LinuxSeed.source_stores` separately
pins the launcher words to the shipped decimal stores, not the comments.
No execution of the Form emitter, loader or instruction fetch is assumed
proved here. PCs are byte offsets from the immutable image base. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64
open Artifact (Bytes)
open LinuxSeed (slice)

inductive Cond where
  | below | aboveEq | eq | ne | belowEq | above
  deriving DecidableEq, Repr

inductive Op where
  | cmpI (bits reg imm : Nat)
  | cmpR (left right : Nat)
  | test (reg : Nat)
  | jcc (cc : Cond) (rel : Int)
  | mov (reg imm : Nat)
  | load (dst base disp : Nat)
  | lea (dst base index scale : Nat)
  | lods (bytes : Nat)
  | stos (bytes : Nat)
  | movzxByte | incRSI | shrRAX32
  | loop (rel : Int)
  | repMovsq | ret | syscall
  deriving DecidableEq, Repr

private def cond : Nat → Option Cond
  | 2 => some .below
  | 3 => some .aboveEq
  | 4 => some .eq
  | 5 => some .ne
  | 6 => some .belowEq
  | 7 => some .above
  | _ => none

private def s8 (n : Nat) : Int := if n < 128 then n else (n : Int) - 256

/-- Partial Intel SDM Vol. 2 decoder. Recognize only the needed forms of
string ops, inc, shift, movzx, register cmp, positive immediate cmp and
positive disp32 load. The shared ModRM/SIB, rel32 and MOV forms use the
backend and command-4 decoders. The input consists of octets. -/
def decode : List Nat → Option (Op × Nat)
  | 0x48 :: 0xad :: _ => some (.lods 8, 2)
  | 0xad :: _ => some (.lods 4, 1)
  | 0x48 :: 0xab :: _ => some (.stos 8, 2)
  | 0xab :: _ => some (.stos 4, 1)
  | 0xaa :: _ => some (.stos 1, 1)
  | 0x0f :: 0xb6 :: 0x06 :: _ => some (.movzxByte, 3)
  | 0x48 :: 0xff :: 0xc6 :: _ => some (.incRSI, 3)
  | 0x48 :: 0xc1 :: 0xe8 :: 0x20 :: _ => some (.shrRAX32, 4)
  | 0xe2 :: d :: _ => some (.loop (s8 d), 2)
  | 0xf3 :: 0x48 :: 0xa5 :: _ => some (.repMovsq, 3)
  | 0xc3 :: _ => some (.ret, 1)
  | 0x0f :: 0x05 :: _ => some (.syscall, 2)
  | 0x0f :: op :: tail => do
      guard (0x80 ≤ op ∧ op < 0x90)
      return (.jcc (← cond (op % 16)) (← rel4 tail), 6)
  | 0x4c :: 0x39 :: tail => do
      let (r, l, n) ← mReg (dModrm 1 0 0 tail)
      return (.cmpR l r, 2+n)
  | 0x48 :: 0x3d :: a :: b :: c :: d :: _ => do
      guard (d < 128)
      return (.cmpI 64 0 (leN [a,b,c,d]), 6)
  | 0x49 :: 0x83 :: m :: imm :: _ => do
      guard (0xf8 ≤ m ∧ imm < 128)
      return (.cmpI 64 (8 + m%8) imm, 4)
  | op :: b :: tail =>
      let bs := op :: b :: tail
      if 0x70 ≤ op ∧ op < 0x80 then (cond (op % 16)).map fun c => (.jcc c (s8 b), 2)
      else if (op = 0x48 ∨ op = 0x4c) ∧ b = 0x8b then do
        match tail with
        | m :: a :: c :: d :: e :: _ =>
          if m / 64 = 2 ∧ m % 8 ≠ 4 ∧ e < 128 then
            return (.load (8*(op/4%2) + m/8%8) (m%8) (leN [a,c,d,e]), 7)
          else match LinuxPort.decode bs with
            | some (.load r base disp, n) => some (.load r base disp, n)
            | _ => none
        | _ => none
      else match dec bs with
        | some (.lea r base i, n) => some (.lea r base i 1, n)
        | some (.leaS r base i, n) => some (.lea r base i 8, n)
        | some (.test r, n) => some (.test r, n)
        | _ => match LinuxPort.decode bs with
          | some (.cmp bits r i, n) => some (.cmpI bits r i, n)
          | some (.mov r i, n) => some (.mov r i, n)
          | _ => none
  | _ => none

abbrev Code := List (Nat × Op × Nat)

/-- No skipped or partially decoded bytes within either block. -/
def block : Nat → Nat → List Nat → Option Code
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel+1, pc, b :: tail => do
    let (op,n) ← decode (b :: tail)
    guard (0 < n ∧ n ≤ tail.length + 1)
    let rest ← block fuel (pc+n) ((b :: tail).drop n)
    return (pc,op,n) :: rest

def image (bs : Bytes) : Option Code := do
  let bad ← block 12 0x16d ((slice bs 0x16d 12).map UInt8.toNat)
  let body ← block 210 0x180 ((slice bs 0x180 210).map UInt8.toNat)
  return bad ++ body

/-- Signed *displacements* from the next byte, not branch destinations. -/
def code : Code :=
  [(0x16d, .mov 7 125, 5), (0x172, .mov 0 60, 5), (0x177, .syscall, 2),
   (0x180, .cmpI 64 2 7, 4), (0x184, .jcc .aboveEq 358, 6),
   (0x18a, .cmpI 32 2 1, 3), (0x18d, .jcc .eq 278, 6),
   (0x193, .cmpI 32 2 4, 3), (0x196, .jcc .eq 301, 6),
   (0x19c, .cmpI 32 2 2, 3), (0x19f, .jcc .below (-52), 2),
   (0x1a1, .cmpI 32 2 6, 3), (0x1a4, .jcc .above (-57), 2),
   (0x1a6, .mov 3 0x100137e0, 5), (0x1ab, .load 6 3 128, 7),
   (0x1b2, .load 1 3 136, 7), (0x1b9, .load 7 3 120, 4),
   (0x1bd, .cmpI 32 2 3, 3), (0x1c0, .jcc .belowEq 140, 6),
   (0x1c6, .cmpR 7 14, 3), (0x1c9, .jcc .aboveEq (-94), 2),
   (0x1cb, .cmpR 6 14, 3), (0x1ce, .jcc .aboveEq (-99), 2),
   (0x1d0, .lea 0 7 1 1, 4), (0x1d4, .cmpR 0 14, 3), (0x1d7, .jcc .above (-108), 2),
   (0x1d9, .lea 0 6 1 1, 4), (0x1dd, .cmpR 0 14, 3), (0x1e0, .jcc .above (-117), 2),
   (0x1e2, .cmpR 1 14, 3), (0x1e5, .jcc .above (-122), 2),
   (0x1e7, .lea 7 15 7 8, 4), (0x1eb, .lea 6 15 6 8, 4), (0x1ef, .load 8 3 144, 7),
   (0x1f6, .test 1, 3), (0x1f9, .jcc .eq 86, 2),
   (0x1fb, .cmpI 64 8 8, 4), (0x1ff, .jcc .eq 77, 2),
   (0x201, .cmpI 64 8 4, 4), (0x205, .jcc .eq 44, 2),
   (0x207, .cmpI 64 8 1, 4), (0x20b, .jcc .ne (-164), 6),
   (0x211, .cmpI 32 2 6, 3), (0x214, .jcc .eq 18, 2),
   (0x216, .lods 8, 2), (0x218, .cmpI 64 0 255, 6), (0x21e, .jcc .above (-183), 6),
   (0x224, .stos 1, 1), (0x225, .loop (-17), 2), (0x227, .ret, 1),
   (0x228, .movzxByte, 3), (0x22b, .incRSI, 3), (0x22e, .stos 8, 2),
   (0x230, .loop (-10), 2), (0x232, .ret, 1),
   (0x233, .cmpI 32 2 6, 3), (0x236, .jcc .eq 16, 2),
   (0x238, .lods 8, 2), (0x23a, .stos 4, 1), (0x23b, .shrRAX32, 4),
   (0x23f, .jcc .ne (-216), 6), (0x245, .loop (-15), 2), (0x247, .ret, 1),
   (0x248, .lods 4, 1), (0x249, .stos 8, 2), (0x24b, .loop (-5), 2),
   (0x24d, .ret, 1), (0x24e, .repMovsq, 3), (0x251, .ret, 1)]

private theorem decode_launcher :
    (do
      let bad ← block 12 0x16d ((slice (LinuxSeed.bytes LinuxSeed.launcher) 109 12).map UInt8.toNat)
      let body ← block 210 0x180 ((slice (LinuxSeed.bytes LinuxSeed.launcher) 128 210).map UInt8.toNat)
      return bad ++ body) = some code := by decide +kernel

theorem image_decodes {bs b} (file : LinuxSeed.decode bs = some b) : image bs = some code := by
  have pin := decode_launcher
  rw [← (LinuxSeed.sections file).launcher, LinuxSeed.slice_slice _ _ _ _ _ (by decide),
    LinuxSeed.slice_slice _ _ _ _ _ (by decide)] at pin
  exact pin

theorem verified_image {bs} (ok : LinuxSeed.verify bs = true) : image bs = some code := by
  obtain ⟨_, _, file⟩ := LinuxSeed.verify_iff.mp ok
  exact image_decodes file

end FormLang.Stage2.LinuxPack
