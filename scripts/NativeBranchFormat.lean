import Lean
import FormLang.Stage2.NativeBranchFormat

/-! Run `scripts/check-proof.py scripts/NativeBranchFormat.lean` after building
`FormLang.Stage2.NativeBranchFormat`. -/
open FormLang.Stage2.NativeBranchFormat FormLang.Backend.Rv64

open Lean in
run_meta do
  for n in #[``bType_arith, ``jType_arith, ``bz_word, ``jmp_word] do
    let axioms ← collectAxioms n
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved branch encoder axiom in {n}: {ax}"
    logInfo m!"Branch encoder audit: {n}: {axioms}"

-- Immediate bit 11 is relocated differently in B and J.
example : bWord 2048 0 0 0 = 0x000000e3 := by decide
example : jWord 2048 0 = 0x0010006f := by decide

-- Minimum signed offsets and one instruction backwards, from natural PCs.
example : (RInstr.beq 5 0 (-1024)).encode = 0x80028063 := by
  erw [← bz_word 1024 0 0 (by decide) (by decide)]
  decide
example : (RInstr.j (-262144)).encode = 0x8000006f := by
  erw [← jmp_word 262144 0 (by decide)]
  decide
example : (RInstr.beq 5 0 (-1)).encode = 0xfe028ee3 := by
  erw [← bz_word 8 7 0 (by decide) (by decide)]
  decide
example : (RInstr.j (-1)).encode = 0xffdff06f := by
  erw [← jmp_word 8 7 (by decide)]
  decide
