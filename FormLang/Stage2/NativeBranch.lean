import FormLang.Stage2.NativeCompiler

/-! Second pass of the dynamic RV64 encoder. The first pass reserves a single
word per branch, and records absolute output word addresses for every Form pc,
including the final ECALL. No target addresses are supplied by the host. -/
namespace FormLang.Stage2.NativeBranch
open NativeCompiler SysCodegen

private def li (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def load (d a : Nat) := setLoad (Sys.arg d) (Sys.arg a)
private def branch (r : Nat) := Sys.ifZero (Sys.arg r)

/-- Map *instruction* offset bits to B and J fields. Byte bits 0 and 1 are zero. -/
private def position (jump : Bool) (bit : Nat) : Nat :=
  if jump then
    if bit = 18 then 31 else if bit ≥ 10 then bit + 2 else if bit = 9 then 20 else bit + 22
  else
    if bit = 10 then 31 else if bit = 9 then 7 else if bit ≥ 3 then bit + 22 else bit + 9

/-- Consume the two's complement residue r16 from high to low, accumulating
in r7. At each step the remaining value is strictly below twice the bit weight. -/
private def scatter (jump : Bool) : Sys.Sys Unit :=
  let width := if jump then 19 else 11
  Sys.unroll width fun i => do
    let bit := width - 1 - i
    li 9 (2^bit)
    sub 8 9 16
    branch 8 (do
      sub 16 16 9
      li 9 (2^(position jump bit))
      add 7 7 9) (pure ())

/-- r14 holds the address to patch, r15 the target address, r5 the sign.
For a negative edge, the minimum signed offset is inclusive. For a positive
edge the same magnitude is excluded. Table addresses increase strictly. -/
private def patch (jump : Bool) : Sys.Sys Unit := do
  let half := if jump then 262144 else 1024
  branch 5 (do
    sub 16 15 14
    li 9 (half - 1)) (do
    sub 16 14 15
    li 9 half)
  sub 8 16 9
  branch 8 (do
    branch 5 (pure ()) (do li 9 (2*half); sub 16 9 16)
    if jump then li 7 0x6f else do
      li 7 0x63
      NativeEncoding.field 4 15 5
    scatter jump
    Sys.store (Sys.arg 14) (Sys.arg 7)) reject

/-- Validate the magnitude *before* adding it to any pointer. Thus even an
all-ones input cannot wrap an address or index outside the relocation table.
r13 = pc, r10 = count - pc, r3 = 0 for B, 1 for J. -/
def targetIndex : Sys.Sys Unit := do
  branch 5 (do
    sub 8 6 10
    branch 8 (add 15 13 6) reject) (do
    sub 8 6 13
    branch 8 (branch 6 reject (sub 15 13 6)) reject)

/-- Load the patch location and the checked destination from the same table. -/
def readPair : Sys.Sys Unit := do
  add 14 11 13
  load 14 14
  add 15 11 15
  load 15 15

private def resolve : Sys.Sys Unit := do
  targetIndex
  branch 12 (do
    readPair
    branch 3 (patch false) (patch true)) (pure ())

/-- Normalize B and J to sign r5, magnitude r6. Negative zero is not canonical. -/
private def relocate : Sys.Sys Unit := do
  li 9 6
  sub 3 3 9
  branch 3 (bounded 4 26 (pure ())) (canonical 6 (do
    li 9 0
    add 6 5 9
    add 5 4 9))
  branch 12 (bounded 5 1 resolve) (pure ())

/-- Run only after the first pass accepted the record opcodes and built the
layout. r10 = record count, r11 = table base. r2 (end of output) is preserved.
r12 = 0 on success, 1 on error. Never publish a partially patched image. -/
def codegen : Sys.Sys Unit := do
  li 1 0x200000
  li 12 0
  li 13 0
  Sys.whileNz (Sys.arg 10) (do
    readRecord
    li 9 5
    sub 8 3 9
    branch 8 (pure ()) (bounded 3 7 relocate)
    li 9 1
    add 13 13 9
    sub 10 10 9)

end FormLang.Stage2.NativeBranch
