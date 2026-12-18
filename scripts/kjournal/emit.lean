import FormLang.Sys.KJournal
import FormLang.Backend.X64Reference
open FormLang Isa Sys.KJournal Backend.X64

#print axioms compiled_prefix
#print axioms kstore_recovery
#print axioms retry
#print axioms completed

def symbol : Phase → String
  | .address => "kj_address"
  | .data => "kj_data"
  | .publish => "kj_publish"
  | .replay => "kj_replay"
  | .clear => "kj_clear"

def main (args : List String) : IO Unit := do
  let [dir, raw] := args | throw (IO.userError "expected directory and GP")
  let some gp := raw.toNat? | throw (IO.userError "invalid GP")
  let save := fun (sym : String) (prog : List Instr) =>
    Backend.X64.writeReference dir sym prog gp
  for p in transaction do save (symbol p) (code p)
  for (name, ps) in [("transaction", transaction), ("recovery", recovery)] do
    IO.FS.writeFile (dir ++ "/" ++ name) (String.intercalate " " (ps.map symbol))
  save "kj_drop" <| (code .replay).map fun
    | .basic (.st 19 21) => .basic (.li 19 0)
    | i => i
  save "kj_wrong" <| (code .replay).map fun
    | .basic (.ld 19 18) => .basic (.li 19 1)
    | i => i
  save "ks_write" (Sys.KStore.code ⟨255,64,true⟩)
