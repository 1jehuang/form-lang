import Lean
import FormLang.Experiments.XpsClip

open Lean FormLang.Backend.X64 FormLang.Experiments.XpsPage FormLang.Experiments.XpsABI

-- Check private helpers too, before writing the independent reference.
run_meta do
  let env ← getEnv
  let targets := #[`FormLang.Experiments.XpsPage, `FormLang.Experiments.XpsMap,
    `FormLang.Experiments.XpsStack, `FormLang.Experiments.XpsABI, `FormLang.Experiments.XpsClip]
  let mut seen := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      seen := seen + 1
      for n in data.constNames do
        for ax in ← collectAxioms n do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError m!"unexpected axiom {ax} in {n}"
  unless seen == targets.size do throwError "incomplete XPS proof audit"

private def record (a : Adapter) : Json :=
  let direct : Option Nat := match a.code.target with
    | .direct rva => some rva
    | .indirect _ => none
  Json.mkObj [("rva", toJson a.rva), ("bytes", toJson (a.bytes.map UInt8.toNat)),
    ("direct", toJson direct)]

def main (args : List String) : IO Unit := do
  let [path, manifest] := args | throw <| IO.userError "usage: emit.lean OUTPUT.o ADAPTERS.json"
  IO.FS.writeBinFile path (elfObj "form_page" ⟨bytes.toArray⟩)
  let spans := Json.mkObj [("efi_main", record entry), ("fk_3_readMap", record readMap),
    ("fk_3_show", record showText), ("fk_4_clip", record clip)]
  IO.FS.writeFile manifest spans.compress
