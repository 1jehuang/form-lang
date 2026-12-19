import FormLang.Machine.ExecLink

namespace FormLang.Machine.ExecMutants
open ExecLink ExecNames

private def reject (src : Sources) (f : Proc.File)
    (expected := "invalid generated code or machine boundaries") : IO Unit := do
  match ExecLink.check src f with
  | .ok _ => throw (IO.userError s!"accepted mutant, expected {expected}")
  | .error e => unless e.startsWith expected do throw (IO.userError s!"expected {expected}, got {e}")

private def flip (f : Proc.File) (i : Nat) := f.set! i (f[i]! ^^^ 1)

private def sealCases (src : Sources) (f : Proc.File) (k : Image) : IO Unit := do
  let t := ExecFile.text f
  for kind in ["enter", "branch", "call"] do
    let some s := k.sites.find? (fun s => s.owner == "decimal" && match s.stmt with
      | .enter .. => kind == "enter"
      | .branch .. => kind == "branch"
      | .call .. => kind == "call"
      | _ => false) | throw (IO.userError s!"missing decimal {kind}")
    -- Both relative transfers end in their displacement, including short jumps.
    let pc := if kind == "enter" then s.pc else s.fall - 1
    let bad := flip f (t.off + (pc - t.base))
    if kind == "enter" then reject src bad s!"decimal: invalid instruction at {pc} ("
    else reject src bad
  let [i] := tables f | throw (IO.userError "symbol table")
  let tab := shdr f i
  let some p := (positions f tab).find? (fun p =>
    (entryAt f tab p).any (·.1 == "fk_2_decimal")) | throw (IO.userError "decimal alias")
  reject src (flip f (p+8)) "bad ABI: decimal"

def run (args : List String) : IO Unit := do
  let [root, dir] := args | throw (IO.userError "expected source and executable directories")
  for (name, exe, before, after) in [
      ("Seal", "seal", "digit + 48", "digit + 49"),
      ("PolicyProbe", "PolicyProbe", "0; 13; 63", "0; 14; 63"),
      ("WordProbe", "WordProbe", "Pte_present_mask", "Pte_write_mask")] do
    let src ← sources root [name]
    let f := (← IO.FS.readBinFile (dir ++ "/" ++ exe)).data
    let k ← IO.ofExcept (ExecLink.check src f)
    if name == "Seal" then sealCases src f k
    reject (src.map fun (deps, body) => (deps, body.replace before after)) f

end FormLang.Machine.ExecMutants

def main (args : List String) : IO Unit := FormLang.Machine.ExecMutants.run args
