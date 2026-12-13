import FormLang.Sys.KStore
import FormLang.Backend.X64
open FormLang Isa Sys.KStore Backend.X64

def main (args : List String) : IO Unit := do
  let [dir, raw] := args | throw (IO.userError "expected output directory and GP")
  let some gp := raw.toNat? | throw (IO.userError "bad GP")
  let save := fun (sym : String) (program : List Instr) => do
    match object sym program gp with
    | .ok bytes => IO.FS.writeBinFile (dir ++ "/" ++ sym ++ ".o") bytes
    | .error e => throw (IO.userError e)
  let partialGrant := code ⟨1, 13, true⟩
  save "ks_first" (code ⟨0, 64, true⟩)
  save "ks_short" partialGrant
  save "ks_readonly" (code ⟨1, 13, false⟩)
  save "ks_empty" (code ⟨2, 0, true⟩)
  save "ks_last" (code ⟨255, 64, true⟩)
  -- Corrupt the generated ISA before normal object lowering.
  save "ks_owner" <| partialGrant.map fun
    | .basic (.sub 20 18 0) => .basic (.li 20 0)
    | i => i
  save "ks_limit" <| partialGrant.map fun
    | .basic (.li 18 13) => .basic (.li 18 14)
    | i => i
  save "ks_peer" <| partialGrant.map fun
    | .basic (.li 18 64) => .basic (.li 18 0)
    | i => i
  save "ks_drop" <| partialGrant.map fun
    | .basic (.st 18 3) => .basic (.li 18 0)
    | i => i
