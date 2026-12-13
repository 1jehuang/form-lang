import Lean
import FormLang.Stage2.NativeConstant

/-! Audit proof dependencies and pin representative production expansion lengths. -/
open FormLang.Backend.Rv64 FormLang.Stage2.NativeConstant

open Lean in
run_meta do
  for n in #[``liS_length, ``li_length, ``liS_tight] do
    let axioms ← collectAxioms n
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"Native constant audit: {n}: {axioms}"

-- Signed immediate boundaries, omitted zero digits, sign bit, and worst case.
example : ([0, 2047, 2048, 4096, 2^31, 2^63, 2^64 - 2048, 2^64 - 1,
    0x123456789abcdef0].map fun n => (li 5 n).length) = [1, 1, 2, 1, 2, 4, 1, 1, 8] := by
  decide
