import FormLang.Backend.X64DispatchPlans
import FormLang.Sys.KCarveX64

open FormLang.Sys.KCarve FormLang.Backend.X64

#print axioms Dispatch.Low.competitor
#print axioms Dispatch.Low.text_size
#print axioms Dispatch.Low.native_dominates
#print axioms carve_srun
#print axioms carve_sysv
#print axioms decoded
#print axioms exactObject

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a reference path")
  IO.FS.writeBinFile path ⟨expected.toArray⟩
  let offsets := (List.range program.length).map fun k => toString (bpos program k)
  IO.FS.writeFile (path ++ ".offsets") (String.intercalate " " offsets)
  IO.FS.writeBinFile (path ++ ".dispatch") ⟨Dispatch.expected.toArray⟩
  let starts := (List.range Dispatch.program.length).map fun k => toString (bpos Dispatch.program k)
  IO.FS.writeFile (path ++ ".dispatch.offsets") (String.intercalate " " starts)
