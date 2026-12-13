import FormLang.Sys.KOwnedMap
import FormLang.Backend.X64
open FormLang Sys.KOwnedMap

#print axioms total
#print axioms contract
#print axioms guarded
#print axioms initial
#print axioms Prefix.ownership
#print axioms crossTenant
#print axioms otherProcess
#print axioms doubleIssue
#print axioms revoke
#print axioms stale

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected object directory")
  for i in List.finRange 4 do
    for put in [true,false] do
      let sym := (if put then "issue" else "revoke") ++ toString i.val
      match Backend.X64.object sym (code i put) 0x10000000 with
      | .ok bytes => IO.FS.writeBinFile (dir ++ "/" ++ sym ++ ".o") bytes
      | .error msg => throw (IO.userError msg)
