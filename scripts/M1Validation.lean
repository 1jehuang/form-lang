import Lean
import FormLang.Stage2.ValidationSys

/-! Regressions for the accepted-input Sys frontend and its rejection boundary.
Run `lake build FormLang.Stage2.ValidationSys` then
`lake env lean --run scripts/M1Validation.lean`.
-/

open FormLang FormLang.Isa FormLang.SelfHost FormLang.Front
open FormLang.Stage2

-- Kernel-checked reference rejection regressions, not host-only string tests.
example : parseString "" = none := rfl
example : parseString "S F" = none := rfl
example : parseString "L 1" = none := rfl
example : parseString "I 0 F" = none := rfl
example : parseString "F F" = none := Validation.malformed_rejected
example : parseString "A 1 0 1 2" = none := rfl
example : parseString "A 1 255 0 0 0" = none := rfl
example : parseString "A 1 0 1 2 99" = none := rfl
example : parseString "A 0" = some (.asm []) := rfl
example : parseString "S A 0 A 0" = some (.seq (.asm []) (.asm [])) := rfl
example : parseString "F" = some (.basic .fence) := rfl

-- The lexer deliberately treats every unknown character as whitespace.
-- This behavior is part of the reference language, not an invalid-byte check.
example : parse [255, 70, 255] = some (.basic .fence) := rfl

-- Fail closed if any transitive proof depends on sorryAx or a custom axiom.
open Lean in
run_meta do
  for n in #[``Validation.front_total, ``Validation.parseN_fence_suffix,
             ``Validation.parse_reject_fence_suffix, ``Validation.nums_reject_short,
             ``Validation.parseN_reject_short_assembly,
             ``Validation.malformed_rejected, ``Validation.malformed_stream,
             ``Validation.malformed_compiles, ``ValidationSys.frontend_gen,
             ``ValidationSys.frontend_correct, ``ValidationSys.frontend_image,
             ``ValidationSys.frontend_total] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M1 validation: {n}: {axs}"

private def inputState (cs : List Nat) : MSt :=
  ⟨fun _ => 0, fun a => if TXT ≤ a then cs[a - TXT]?.getD 0 else 0⟩

private def checkFrontend (text : String) : IO Unit := do
  let cs := text.toList.map Char.toNat
  let expected := (fin cs (none, ⟨0, 0, []⟩)).out
  match Isa.exec 10000 (Sys.gen ValidationSys.frontend) (inputState cs) with
  | none => throw (IO.userError s!"Sys frontend did not terminate on {repr text}")
  | some (out, _) =>
    let actual := (List.range expected.length).map fun i => out.mem (IN + i)
    unless actual == expected do
      throw (IO.userError s!"Sys frontend word mismatch on {repr text}")
    unless out.regs 2 == IN + expected.length do
      throw (IO.userError s!"Sys frontend cursor mismatch on {repr text}")
    IO.println s!"M1 validation: frontend {repr text}: {actual.length} words, exact cursor"

def main : IO Unit := do
  for text in ["", "F", "F F", "S F", "L 1", "L 1 42", "A 0",
               "A 1 255 0 0 0", "S L 1 5 W 1 M 1 1 2"] do
    checkFrontend text
  IO.println "M1 validation: passed. Malformed streams still run, native rejection remains open."
