import Lean

/-! Source-side regression check, run before building the kernel suites.
Use Lean's header parser, not a search for the spelling of a generator. This
covers the whole kernel and architecture families, including modules outside
the default Lake target. It is not a substitute for building or auditing them. -/
open Lean System

private def family (dir : FilePath) (stem : String) : IO (Array FilePath) := do
  let mut roots := #[]
  for entry in ← dir.readDir do
    if entry.fileName.startsWith stem && entry.fileName.endsWith ".lean" then
      roots := roots.push entry.path
  if roots.isEmpty then throw (IO.userError s!"no kernel sources: {dir}/{stem}*.lean")
  return roots

def main : IO Unit := do
  let fixed : Array FilePath := #["FormLang/Architecture.lean", "FormLang/Backend/Rv64Main.lean",
    "FormLang/Backend/X64Main.lean"]
  let roots := fixed ++ (← family "FormLang/Sys" "K") ++ (← family "FormLang/Architecture" "")
  let mut pending := roots.map fun path => (path, [path.toString])
  let mut seen : Std.HashSet FilePath := {}
  while let some (path, chain) := pending.back? do
    pending := pending.pop
    if seen.contains path then continue
    seen := seen.insert path
    let (imports, _, messages) ← Elab.parseImports (← IO.FS.readFile path) path.toString
    if messages.hasErrors then throw (IO.userError s!"invalid import header: {path}")
    for i in imports do
      if i.module == `FormLang.Sys.Core then
        throw (IO.userError ("kernel reaches Sys.Core: " ++ String.intercalate " -> " chain.reverse))
      let dep : FilePath := (i.module.toString.replace "." "/") ++ ".lean"
      if (`FormLang).isPrefixOf i.module || (← dep.pathExists) then
        pending := pending.push (dep, dep.toString :: chain)
  IO.println s!"PASS: {roots.size} kernel roots, {seen.size} local sources without Sys.Core"
