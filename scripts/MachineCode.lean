import FormLang.Machine.Admission
import FormLang.Machine.ObjectGenerated
import FormLang.Machine.ArenaGenerated
import FormLang.Machine.VectorCheck

/-! Reference admission for actual compiler and linker outputs. All jobs
must succeed. The input to the scalar checker is --kind form, not source
text, textual disassembly, or an ELF supplied as its own reference. -/
open FormLang.Machine

private def compileError {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"machine verification refused: {msg}")

private def scalar (src dst : String) (kind : Target.Format) : IO Unit := do
  let rows ← IO.FS.readBinFile src
  let file ← IO.FS.readBinFile dst
  let some c := Target.check rows file kind | compileError s!"{src} → {dst}"
  -- Keep the decoder independent. Also compare the entire emitted SysV
  -- container against the verified constructive writer on the same rows.
  if let .sysv name gp out := kind then
    let some expected := ObjectGenerated.emit c name gp out | compileError s!"{src} → {dst}"
    unless file.data == expected.data do compileError s!"{src} → {dst}"
  if let .arena name out := kind then
    let some expected := ArenaGenerated.emit c name out | compileError s!"{src} → {dst}"
    unless file.data == expected.data do compileError s!"{src} → {dst}"
  IO.println s!"checked {dst}: {c.length} scalar rows, {file.size} file bytes"

private def abi (s : String) : Option Obj.Result := do
  match s.splitOn "," with
  | ["void"] => some .void
  | [a] => return .one (← a.toNat?)
  | [a,b] => return .pair (← a.toNat?) (← b.toNat?)
  | _ => none

private def kernel (src dst : String) : IO Unit := do
  let i ← Proc.readInputs src
  let f := (← IO.FS.readBinFile dst).data
  match Kernel.admit i f with
  | .error e => compileError s!"{dst}: {e}"
  | .ok k =>
    IO.println s!"checked {dst}: {BootElf.textSize f} text bytes, {k.sites.length} sites, {i.ordinary.length} procedures, {i.trusted.length} primitives"

private def jobs : List String → IO Unit
  | [] => pure ()
  | "rv64" :: src :: dst :: rest => do
    scalar src dst .rv64
    jobs rest
  | "vector" :: src :: dst :: rest => do
    let rows ← IO.FS.readBinFile src
    let file ← IO.FS.readBinFile dst
    unless VectorCheck.check rows file do compileError s!"{src} → {dst}"
    IO.println s!"checked {dst}: {rows.size / 32} mixed rows, {file.size} file bytes"
    jobs rest
  | "sysv" :: src :: dst :: sym :: "arg3" :: out :: rest => do
    let some o := abi out | compileError "expected void, R or R,S"
    scalar src dst (.arena sym o)
    jobs rest
  | "sysv" :: src :: dst :: sym :: base :: out :: rest => do
    let some gp := base.toNat? | compileError "base must be arg3 or a decimal word"
    if gp ≥ 2^64 then compileError "base out of range"
    let some o := abi out | compileError "expected void, R or R,S"
    scalar src dst (.sysv sym (UInt64.ofNat gp) o)
    jobs rest
  | "kernel" :: src :: dst :: rest => do
    kernel src dst
    jobs rest
  | _ => compileError "expected rv64 ISA ELF | vector ISA ELF | sysv ISA OBJECT SYMBOL BASE RETURNS | kernel SOURCE_DIR ELF"

def main (args : List String) : IO Unit := do
  if args.isEmpty then compileError "no artifact"
  jobs args
