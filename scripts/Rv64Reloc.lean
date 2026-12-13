import Lean
import FormLang.Backend.Rv64

open FormLang Isa Backend.Rv64

open Lean in
run_meta do
  for name in #[``Reloc.lookup, ``Reloc.target, ``Reloc.emit_eq, ``Reloc.program_eq, ``Reloc.words_eq] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved relocation axiom in {name}: {ax}"
    logInfo m!"Relocation: {name}: {axioms}"

private def check (code : List Instr) (good : Bool) : IO Unit := do
  match Reloc.words code, lower code with
  | .ok a, .ok b => unless good && a == b do throw (IO.userError "unexpected relocation success or differing bytes")
  | .error a, .error b => unless !good && a == b do throw (IO.userError s!"unexpected rejection: {a} / {b}")
  | _,_ => throw (IO.userError "relocation result differs from specification")

def main : IO Unit := do
  let mixed : List Instr := [.bz 1 4,.basic (.li 0 0x123456789abcdef0),.basic (.sub 0 1 2),.jmp (-3)]
  unless Reloc.layout mixed == #[0,1,9,13,14] do throw (IO.userError "wrong variable-width layout")
  let .ok words := Reloc.words mixed | throw (IO.userError "mixed program rejected")
  unless words[0]? == some (beq 6 0 56) && words[13]? == some (jal 0 (-52)) &&
      words[14]? == some ecall do throw (IO.userError "wrong mixed branch or halt")
  check mixed true
  check [] true
  check [.jmp 0] true
  check [.jmp 1] true
  check [.jmp (-1)] false
  check [.bz 1 2] false
  check [.bz 27 0] false
  check [.basic (.li 27 0),.basic (.ld 0 27)] true
  check [.basic (.li 27 0),.jmp 0] false
  let pad := fun n => List.replicate n (Instr.basic .fence)
  check (.bz 0 1023 :: pad 1022) true
  check (.bz 0 1024 :: pad 1023) false
  check (pad 1024 ++ [.bz 0 (-1024)]) true
  check (pad 1025 ++ [.bz 0 (-1025)]) false
  IO.println "PASS: 13 two-pass RV64 layout controls including signed branch boundaries and zero-temp fallback"
