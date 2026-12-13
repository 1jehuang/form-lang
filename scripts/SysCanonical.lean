import Lean
import FormLang.Stage2.SysRecords
import FormLang.Backend.Rv64

/-! Run `lake env lean --run scripts/SysCanonical.lean` after building imports. -/
open FormLang FormLang.Isa FormLang.Stage2

open Lean in
run_meta do
  for n in #[``SysCanonical.check_spec, ``SysCanonical.check_roundtrip,
             ``SysRecords.scan_spec, ``SysRecords.compiled] do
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

private def spans : IO Unit := do
  let program := Sys.gen SysRecords.scan
  let image := compile program
  match Backend.Rv64.lower image with
  | .error e => throw (IO.userError s!"RV64 traversal lowering failed: {e}")
  | .ok _ => pure ()
  let valid := [5,0,0,0]
  let invalid := [7,1,0,0]
  for (ws,consumed) in [([],0),([5],0),([5,0],0),([5,0,0],0),(valid,4),
      (valid ++ [5,0],4),(invalid ++ valid,4),(valid ++ invalid ++ valid,8),
      (valid ++ [8,2,1,2] ++ [7,1,1,0],12)] do
    for sentinel in [0,255] do
      let initial : MSt := ⟨fun r => if r = 16 then 100 else if r = 21 then ws.length else 93,
        fun i => if i < 100 then sentinel else ws[i-100]?.getD sentinel⟩
      let some (src,_) := Isa.exec 512 program initial
        | throw (IO.userError "span source did not halt")
      let run := Backend.Rv64.interp image initial 1024
      unless run.halted do throw (IO.userError "span ISA did not halt")
      for out in [src,run.st] do
        unless out.regs 16 == 100+consumed && out.regs 21 == 0 &&
            out.regs 23 == (if PrefixCheck.records ws then 0 else 1) do
          throw (IO.userError s!"bad raw span result: {ws}")
  IO.println "Sys records: 18 bounded source/ISA span controls passed"

def main : IO Unit := do
  spans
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
