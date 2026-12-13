import Lean
import FormLang.Stage2.SysCanonical
import FormLang.Backend.Rv64

/-! Run `lake env lean --run scripts/SysCanonical.lean` after building imports. -/
open FormLang FormLang.Isa FormLang.Stage2

open Lean in
run_meta do
  for n in #[``SysCanonical.check_spec, ``SysCanonical.check_roundtrip] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

private def checkRecord (program : Stmt) (image : List Instr) (op a b c : Nat) : IO Unit := do
  let initial : MSt := ⟨fun r => match r with
    | 17 => op | 18 => a | 19 => b | 20 => c | _ => r + 100, fun i => i + 42⟩
  let input := [op,a,b,c]
  let expected := if PrefixCheck.canonical op a b c then 0 else 1
  let some (source, _) := Isa.exec 256 program initial
    | throw (IO.userError s!"source did not halt: {input}")
  let machine := Backend.Rv64.interp image initial 256
  unless machine.halted do throw (IO.userError s!"ISA did not halt: {input}")
  for r in [:32] do
    let value := if r == 23 then expected else initial.regs r
    unless source.regs r == value && machine.st.regs r == value do
      throw (IO.userError s!"wrong r{r} for {input}: expected {value}, source {source.regs r}, ISA {machine.st.regs r}")

def main : IO Unit := do
  let program := Sys.gen SysCanonical.check
  let image := compile program
  match Backend.Rv64.lower image with
  | .error e => throw (IO.userError s!"RV64 lowering failed: {e}")
  | .ok _ => pure ()
  -- Include invalid tags, nonzero padding, both negative zeros, bad signs,
  -- and both sides of the subword width boundary.
  let fields := [0,1,2,3,255]
  let tags := List.range 11 ++ [255]
  for op in tags do for a in fields do for b in fields do for c in fields do
    checkRecord program image op a b c
  IO.println s!"Sys canonical: {tags.length * fields.length ^ 3} source/ISA controls passed"
