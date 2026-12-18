import Lean
import FormLang.Experiments.XpsMap

open FormLang.Backend.X64 FormLang.Experiments.XpsPage

-- Check private helpers too, before writing the independent reference.
open Lean in
run_meta do
  let env ← getEnv
  let targets := #[`FormLang.Experiments.XpsPage, `FormLang.Experiments.XpsMap]
  let mut seen := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      seen := seen + 1
      for n in data.constNames do
        for ax in ← collectAxioms n do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError m!"unexpected axiom {ax} in {n}"
  unless seen == targets.size do throwError "incomplete XPS proof audit"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: emit.lean OUTPUT.o"
  IO.FS.writeBinFile path (elfObj "form_page" ⟨bytes.toArray⟩)
