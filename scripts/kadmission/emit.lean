import FormLang.Sys.KAdmissionX64
open FormLang.Sys.KAdmission

#print axioms arena_bounds
#print axioms transition_homed

def main (args : List String) : IO Unit := do
  let dir :: ids := args | throw <| IO.userError "expected output directory and tenant IDs"
  if ids.isEmpty then throw <| IO.userError "missing tenant"
  for id in ids do
    let some n := id.toNat? | throw <| IO.userError "invalid tenant"
    if h : n < 65536 then
      for b in [false, true] do
        for (name, op) in [("reserve", Op.reserve), ("dispatch", .dispatch), ("finish", .finish)] do
          let sym := s!"kadmission_{n}_{b.toNat}_{name}"
          match admissionObject sym ⟨n, h⟩ b op with
          | .ok obj => IO.FS.writeBinFile (System.FilePath.mk dir / (sym ++ ".o")) obj
          | .error e => throw <| IO.userError e
    else throw <| IO.userError "tenant out of range"
