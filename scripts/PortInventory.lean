import Lean.Environment

/-! Independent denominator for the port survey. Count original theorem entries
before filtering for transport or checker limits, including private and
generated names. Each module table is counted on its own. -/
open Lean

def main (modules : List String) : IO Unit := do
  unless !modules.isEmpty do throw (IO.userError "empty port inventory")
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun s => {module := s.toName}) {}
  for moduleName in modules do
    let some idx := env.getModuleIdx? moduleName.toName
      | throw (IO.userError s!"missing module {moduleName}")
    let mut count := 0
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let some decl := env.find? name | throw (IO.userError s!"missing declaration {name}")
      if decl.isTheorem then count := count + 1
    IO.println s!"{moduleName} {count}"
