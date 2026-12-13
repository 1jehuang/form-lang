import Lean
import FormLang.Stage2.SysReloc

open FormLang Isa Backend.Rv64 Stage2

open Lean in
run_meta do
  for name in #[``Reloc.lookup, ``Reloc.target, ``Reloc.emit_eq, ``Reloc.program_eq, ``Reloc.words_eq,
      ``SysReloc.table_of_layout, ``SysReloc.rejected, ``SysReloc.resolved, ``SysReloc.valid_iff,
      ``SysReloc.capacity, ``NativeBranch.branch_fields, ``NativeBranch.jump_fields] do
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

-- Run the actual generated patch loop. Only branch destinations are patched.
-- All addresses use the nonzero absolute base expected by the first pass.
private def runtime (raw : List Nat) (table : List Nat) (expected : List (Nat × Nat))
    (bad : Bool := false) : IO Unit := do
  let output := 0x500000
  let addr := 0x400000
  let words := table.map (output + ·)
  let endp := output + table.getLast! + 1
  let mem := loadImg (loadImg (fun _ => 0xbad) SelfHost.OUT raw) addr words
  let init : MSt := ⟨fun r => match r with
      | 2 => endp | 10 => raw.length / 4 | 11 => addr | _ => 0,mem⟩
  let run := interp (compile (Sys.gen NativeBranch.codegen)) init 20000
  unless run.halted && run.st.regs 12 == bad.toNat && run.st.regs 2 == endp do
    throw (IO.userError s!"unexpected status/cursor for {raw}")
  for off in [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,table.getLast!] do
    let want := (expected.lookup off).getD 0xbad
    unless run.st.mem (output+off) == want do
      throw (IO.userError s!"unexpected patch for {raw} at {off}")
  for i in [:words.length] do
    unless run.st.mem (addr+i) == mem (addr+i) do throw (IO.userError "table corrupted")

def main : IO Unit := do
  let mixed : List Instr := [.bz 1 4,.basic (.li 0 0x123456789abcdef0),.basic (.sub 0 1 2),.jmp (-3)]
  unless Reloc.layout mixed == #[0,1,9,13,14] do throw (IO.userError "wrong variable-width layout")
  let .ok words := Reloc.words mixed | throw (IO.userError "mixed program rejected")
  unless words[0]? == some (beq 6 0 56) && words[13]? == some (jal 0 (-52)) &&
      words[14]? == some ecall do throw (IO.userError "wrong mixed branch or halt")
  runtime (assemble mixed) (Reloc.layout mixed).toList [(0,beq 6 0 56),(13,jal 0 (-52))]
  runtime [7,0,0,0] [0,1] [(0,jal 0 0)]
  runtime [6,26,0,1] [0,1] [(0,beq 31 0 4)]
  for invalid in [[6,27,0,1],[6,0,1,0],[7,1,0,0],[7,0,1,1],[7,2,1,0],
      [7,0,2,0],[7,1,1,0],[6,0,0,2^64-1],[7,1,2^64-1,0]] do
    runtime invalid [0,1] [] true
  IO.println "PASS: Sys branch pass, mixed widths, negative jump, ECALL, self-loop and nine rejection controls"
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
