import FormLang.Machine.ExecFile
import FormLang.Machine.ExecNames
import FormLang.Machine.ExecSource
import FormLang.Machine.ExecData

namespace FormLang.Machine.ExecFixtures
open ExecFile ExecNames

private def check (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def reject (x : Except String α) (expected : String) : IO Unit :=
  match x with
  | .ok _ => throw (IO.userError s!"expected refusal: {expected}")
  | .error e => check (e == expected) s!"expected {expected}, got {e}"

private def binary (f : Proc.File) (name : String) : IO Proc.Names := do
  check (accept f) name
  let ns ← IO.ofExcept (ExecNames.read f)
  check (resolve ns "_start" == some (entry f)) s!"{name}: entry"
  check (!accept (f.set! 124 7)) "writable text"
  for bad in [f.set! 0 0, f.extract 0 (f.size-1)] do
    check (!accept bad) "magic or truncation"
    reject (ExecNames.read bad) "invalid ELF64 executable section header"
  let t := text f
  check (!t.valid (f.extract 0 (t.off + t.filesz - 1)) 5) "text past EOF"
  let [i] := tables f | throw (IO.userError "symbol table count")
  let s := shdr f i
  let str := strings f s
  reject (ExecNames.read (f.set! (s+4) 0)) "expected one static symbol table"
  let err := "invalid static symbol or string table"
  let last := len f str - 1
  let broken := f.set! (off f str + last) 1
  check ((cstring broken str last).isNone) "unterminated name"
  reject (ExecNames.read broken) err
  let some p := (positions f s).find? (fun p => (entryAt f s p).isSome)
    | throw (IO.userError "missing named symbol")
  reject (ExecNames.read (f.set! (off f str + BootElf.word f p) 255)) err
  reject (ExecNames.read (f.set! (p+3) 255)) err
  return ns

private def globals (f : Proc.File) (ns : Proc.Names) (src : String) (build : Bool) : IO Unit := do
  let m := (← IO.ofExcept (ExecSource.read src)).m
  let validate := fun file syms => ExecData.find (ro file) (space file) [m] syms
  let g ← IO.ofExcept (validate f ns)
  let err := "invalid global data layout"
  check (!accept (f.set! 236 7)) "executable data"
  let key := if build then "environment" else "image"
  check ((g.lookup key).isSome) key
  let shifted := ns.map fun (k,v) => (k, if k == key then v+1 else v)
  reject (validate f shifted) err
  if build then
    let some b := m.strings.lookup "sourceSuffix" | throw (IO.userError "missing literal")
    let some addr := g.lookup "sourceSuffix" | throw (IO.userError "missing literal address")
    check (b == ".form".toUTF8.data) "source suffix"
    let pos := (constants f).off + (addr - (constants f).base)
    for i in [pos, pos+b.size] do
      let changed := f.set! i 1
      check (accept changed) "literal mutation changed layout"
      reject (validate changed ns) err

private def sources : IO Unit := do
  let header := "system\n"
  let helper := "machine fk_1_custom_name:\n"
  let proc := "proc custom_name x\nreturn x\nend\n"
  for row in [helper, proc] do
    let u ← IO.ofExcept (ExecSource.read (header ++ row))
    check (ExecSource.names u == ["custom_name"]) "custom label"
    for other in [helper, proc] do
      reject (ExecSource.read (header ++ row ++ other)) "duplicate procedure or helper"
  reject (ExecSource.read proc) "expected standalone system header"
  reject (ExecSource.read "system\ninvalid\n") "invalid"

def run (args : List String) : IO Unit := do
  let [root, dir] := args | throw (IO.userError "expected source and executable directories")
  for name in ["Build", "seal", "pack", "form-kernel", "PolicyProbe"] do
    let f := (← IO.FS.readBinFile (dir ++ "/" ++ name)).data
    let ns ← binary f name
    if name == "Build" || name == "seal" then
      let src ← IO.FS.readFile (root ++ if name == "Build" then "/Build.form" else "/Seal.form")
      globals f ns src (name == "Build")
  sources

end FormLang.Machine.ExecFixtures

def main (args : List String) : IO Unit := FormLang.Machine.ExecFixtures.run args
