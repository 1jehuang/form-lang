import FormLang.Stage2.NativeCompiler

/-! # Variable-length RV64 literals in Sys

Keep a sign flag and the distance from 0 (positive) or -1 (negative).
This representation fits 63 bits, including INT64_MIN. Complementing the
low digit for negative inputs makes the rounding rule independent of sign.
The three pending digits fit in registers, with no scratch-memory contract.
-/
namespace FormLang.Stage2.NativeLiteral
open NativeCompiler SysCodegen

private def imm (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def branch (r : Nat) := Sys.ifZero (Sys.arg r)
private def loop (r : Nat) := Sys.whileNz (Sys.arg r)
private def skip := Sys.emit .skip
local infixr:30 " >>> " => thenBlock
private def copy (d a : Nat) := imm d 0 >>> add d d a

/-- Extract the high 51 bits of r5 by shifting one bit at a time into r13.
Clear bit 62 before doubling, so no intermediate depends on wraparound.
Recover the low digit in r6 by subtracting the shifted quotient. -/
private def divide : Sys.Sys Unit :=
  imm 13 0 >>> copy 14 5 >>> imm 15 51 >>> imm 16 (2^62) >>> imm 9 1 >>>
  loop 15 (
    add 13 13 13 >>> sub 8 16 14 >>>
    branch 8 (sub 14 14 16 >>> add 13 13 9) skip >>>
    add 14 14 14 >>> sub 15 15 9) >>>
  copy 8 13 >>> NativeEncoding.double 12 >>> sub 6 5 8 >>>
  imm 8 2048 >>> sub 8 8 6 >>> branch 8 (add 13 13 9) skip

/-- r3 is nonzero for negative words. Convert the magnitude digit to the
unsigned 12-bit field used by ADDI or ADDIW. -/
private def digit := branch 3 skip (imm 8 4095 >>> sub 6 8 6)

private def large := imm 8 (2^31-1) >>> sub 17 5 8

private def push :=
  divide >>> digit >>> copy 20 19 >>> copy 19 18 >>> copy 18 6 >>>
  imm 9 1 >>> add 18 18 9 >>>
  -- A negative quotient -q has distance q-1 from -1.
  branch 3 (copy 5 13) (sub 5 13 9) >>> large

private def lowAdd (op : Nat) :=
  branch 6 skip (emitChunk (op, [(4,7,5), (4,15,5), (6,20,0)]))

private def baseCase :=
  imm 8 2048 >>> sub 8 8 5 >>>
  branch 8
    (divide >>> digit >>> branch 3 skip (imm 8 (2^20) >>> sub 13 8 13) >>>
      emitChunk (0x37, [(4,7,5), (13,12,0)]) >>> lowAdd 0x1b)
    (copy 6 5 >>> digit >>> emitChunk (0x13, [(4,7,5), (6,20,0)]))

/-- Materialise r5 in the native home of Form register r4. Requires r4 ≤ 26,
r5 < 2^64 and room for the result at r2. Advances r2 and clobbers only
r3, r5..9 and r13..20. A pending digit is stored plus one, reserving zero
for the end of the stack (zero digits still need a SLLI). -/
def emit : Sys.Sys Unit :=
  imm 8 (2^63-1) >>> sub 3 5 8 >>>
  branch 3 skip (imm 8 (2^64-1) >>> sub 5 8 5) >>>
  imm 18 0 >>> imm 19 0 >>> imm 20 0 >>> large >>> loop 17 push >>>
  baseCase >>>
  loop 18 (
    emitChunk (0xc01013, [(4,7,5), (4,15,5)]) >>>
    sub 6 18 9 >>> lowAdd 0x13 >>> copy 18 19 >>> copy 19 20 >>> imm 20 0)

end FormLang.Stage2.NativeLiteral
