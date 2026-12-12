import Lean
import FormLang.Stage2.SysValidate
import FormLang.Backend.Rv64

/-! Execute the generated guard as both source and compiled Form ISA code.
Run `lake build FormLang.Stage2.SysValidate` then
`lake env lean --run scripts/SysValidate.lean`.
-/

open FormLang FormLang.Isa FormLang.SelfHost FormLang.Front
open FormLang.Stage2

open Lean in
run_meta do
  for n in #[``Validation.front_total_with_end, ``SysValidate.guard_gen,
             ``SysValidate.guard_spec, ``SysValidate.guard_accept,
             ``SysValidate.guard_reject_suffix, ``SysValidate.checkedFrontend_gen,
             ``SysValidate.checkedFrontend_accept,
             ``SysValidate.checkedFrontend_reject_malformed,
             ``SysValidate.checkedFrontend_reject_isa] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"Sys span guard: {n}: {axs}"

private def inputState (cs : List Nat) : MSt :=
  ⟨fun r => r + 100, fun a =>
    if TXT ≤ a ∧ a < TXT + cs.length then cs[a - TXT]?.getD 0 else 0⟩

private def check (text : String) (accept : Bool) : IO Unit := do
  let cs := text.toList.map Char.toNat
  let program := Sys.gen SysValidate.checkedFrontend
  let image := compile program
  let initial := inputState cs
  let machine := Backend.Rv64.interp image initial 100000
  unless machine.halted do
    throw (IO.userError s!"compiled guard failed to halt on {repr text}")
  let status := machine.st.regs 23
  unless (status == 0) == accept do
    throw (IO.userError s!"compiled guard wrong status on {repr text}: {status}")
  match Isa.exec 10000 program initial with
  | none => throw (IO.userError s!"source guard failed to halt on {repr text}")
  | some (source, _) =>
    unless source.regs 23 == status do
      throw (IO.userError s!"source/ISA status mismatch on {repr text}")
  let words := (fin cs (none, ⟨0, 0, []⟩)).out
  unless machine.st.regs 21 == IN + words.length do
    throw (IO.userError s!"saved frontend cursor mismatch on {repr text}")
  let actual := (List.range words.length).map fun i => machine.st.mem (IN + i)
  unless actual == words do
    throw (IO.userError s!"guard changed serialized words on {repr text}")
  -- This checks backend admissibility, not an RV64 execution-chain proof.
  match Backend.Rv64.lower image with
  | .error e => throw (IO.userError s!"RV64 lowering failed: {e}")
  | .ok _ => pure ()
  IO.println s!"Sys span guard: {repr text}: status={status}, source/ISA agree, serialization preserved"

def main : IO Unit := do
  for text in ["F", "L 1 42", "S F F", "I 1 F F", "W 1 F", "A 0",
               "S A 0 A 0", "A 1 0 1 42 0"] do
    check text true
  for text in ["F F", "F 0", "L 1 42 F", "S F F F", "A 0 F", "S F"] do
    check text false
  -- Explicit regression of the remaining limitation: span validation alone
  -- cannot reject a well-sized raw assembly instruction with an invalid opcode.
  check "A 1 255 0 0 0" true
  IO.println "Sys span guard: passed. Invalid raw assembly opcode acceptance remains open."
