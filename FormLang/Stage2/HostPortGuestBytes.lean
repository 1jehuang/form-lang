import FormLang.Stage2.HostPortGuestBranch

/-!
# Fetch the private `invoke` helper in the checked ELF

A partial decoder for the forms at 0x2f0..0x347. The immediate values,
branch displacements, ModRM/SIB, operand sizes and register choices come
from the image. Stop before the outer RET, handled by LinuxExec. See Intel
SDM 253665-086US, Vol. 2. RX data reads use the same immutable bytes as
instruction fetch, *not* the ordinary writable data translation.
-/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open LinuxSeed (imageBase slice)
open Hardware.SysVLeaf (Gpr)
open Backend.X64 (leN rel4)

inductive Op where
  | cmp (bits imm : Nat)
  | ja (d : Int)
  | lookup (disp : Nat)
  | testB
  | je (d : Int)
  | push (r : Gpr)
  | jae (d : Int)
  | mov (r : Gpr) (v : Nat)
  | alloc (n : Nat)
  | leaBP (off : Nat)
  | copySP
  | zeroA
  | fill
  | callB
  | free (n : Nat)
  | pop (r : Gpr)
  deriving DecidableEq, Repr

/-- Admit only nonnegative sign-extended immediates for the data and
stack operations. Near Jcc uses the existing signed rel32 decoder. -/
def decode : List Nat → Option (Op × Nat)
  | 0x48 :: 0x83 :: 0xfa :: i :: _ => if i < 128 then some (.cmp 64 i,4) else none
  | 0x83 :: 0xfa :: i :: _ => if i < 128 then some (.cmp 32 i,3) else none
  | 0x0f :: 0x87 :: t => (rel4 t).map fun d => (.ja d,6)
  | 0x48 :: 0x8b :: 0x1c :: 0xd5 :: a :: b :: c :: d :: _ =>
    if d < 128 then some (.lookup (leN [a,b,c,d]),8) else none
  | 0x48 :: 0x85 :: 0xdb :: _ => some (.testB,3)
  | 0x0f :: 0x84 :: t => (rel4 t).map fun d => (.je d,6)
  | 0x55 :: _ => some (.push .rbp,1)
  | 0x41 :: 0x57 :: _ => some (.push .r15,2)
  | 0x41 :: 0x56 :: _ => some (.push .r14,2)
  | 0x73 :: i :: _ => if i < 128 then some (.jae i,2) else none
  | 0x41 :: 0xbf :: a :: b :: c :: d :: _ => some (.mov .r15 (leN [a,b,c,d]),6)
  | 0x41 :: 0xbe :: a :: b :: c :: d :: _ => some (.mov .r14 (leN [a,b,c,d]),6)
  | 0x48 :: 0x81 :: 0xec :: a :: b :: c :: d :: _ =>
    if d < 128 then some (.alloc (leN [a,b,c,d]),7) else none
  | 0x48 :: 0x8d :: 0x6c :: 0x24 :: i :: _ => if i < 128 then some (.leaBP i,5) else none
  | 0x48 :: 0x89 :: 0xe7 :: _ => some (.copySP,3)
  | 0x31 :: 0xc0 :: _ => some (.zeroA,2)
  | 0xb9 :: a :: b :: c :: d :: _ => some (.mov .rcx (leN [a,b,c,d]),5)
  | 0xf3 :: 0x48 :: 0xab :: _ => some (.fill,3)
  | 0xff :: 0xd3 :: _ => some (.callB,2)
  | 0x48 :: 0x81 :: 0xc4 :: a :: b :: c :: d :: _ =>
    if d < 128 then some (.free (leN [a,b,c,d]),7) else none
  | 0x41 :: 0x5e :: _ => some (.pop .r14,2)
  | 0x41 :: 0x5f :: _ => some (.pop .r15,2)
  | 0x5d :: _ => some (.pop .rbp,1)
  | _ => none

abbrev Code := List (Nat × Op × Nat)

def block : Nat → Nat → List Nat → Option Code
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n+1, pc, b :: t => do
    let (op,len) ← decode (b :: t)
    guard (0 < len ∧ len ≤ t.length + 1)
    let rest ← block n (pc+len) ((b :: t).drop len)
    return (pc,op,len) :: rest

def image (bs : Bytes) := block 23 0x2f0 ((slice bs 0x2f0 88).map UInt8.toNat)

def fetch (bs : Bytes) (pc : Nat) := (image bs).bind (List.lookup pc)

def code : Code :=
  [(0x2f0,.cmp 64 63,4), (0x2f4,.ja (-397),6), (0x2fa,.lookup 0x400800,8),
   (0x302,.testB,3), (0x305,.je (-414),6), (0x30b,.push .rbp,1),
   (0x30c,.push .r15,2), (0x30e,.push .r14,2), (0x310,.cmp 32 20,3),
   (0x313,.jae 12,2), (0x315,.mov .r15 0x18000000,6), (0x31b,.mov .r14 0x1000000,6),
   (0x321,.alloc 216,7), (0x328,.leaBP 96,5), (0x32d,.copySP,3), (0x330,.zeroA,2),
   (0x332,.mov .rcx 27,5), (0x337,.fill,3), (0x33a,.callB,2), (0x33c,.free 216,7),
   (0x343,.pop .r14,2), (0x345,.pop .r15,2), (0x347,.pop .rbp,1)]

variable {bs : Bytes} {pc len id : Nat} {op : Op}

theorem decoded (ok : LinuxSeed.verify bs = true) : image bs = some code := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  unfold image
  rw [show 0x2f0 = 0x100 + 0x1f0 by decide,← LinuxSeed.slice_slice bs 0x100 624 _ 88 (by decide),
    (LinuxSeed.sections file).launcher]
  decide +kernel

theorem fetched (ok : LinuxSeed.verify bs = true) (atPC : code.lookup pc = some (op,len)) :
    fetch bs pc = some (op,len) := by rw [fetch,decoded ok]; exact atPC

/-- Restrict RX data reads to whole, aligned qwords in this image.
`unpack` reads little-endian words without manufacturing a partial tail. -/
def rx (bs : Bytes) (a : Nat) : Option Nat :=
  if imageBase ≤ a ∧ (a-imageBase)%8 = 0 then (LinuxSeed.unpack bs)[(a-imageBase)/8]? else none

theorem table (bs : Bytes) (hi : id < 64) :
    rx bs ((0x400800 + 8*id)%2^64) = LinuxSeed.address bs id := by
  unfold rx LinuxSeed.address LinuxSeed.readTable imageBase
  rw [Nat.mod_eq_of_lt (by omega : 0x400800 + 8*id < 2^64),ite_eq_left (by omega),
    show (0x400800 + 8*id - 0x400000)/8 = 256+id by omega]
  simp [hi]

end FormLang.Stage2.HostPort.Invoke
