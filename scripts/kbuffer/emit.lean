import FormLang.Sys.KBuffer
import FormLang.Backend.X64
open FormLang Isa Sys.KBuffer Backend.X64

private def emitObj (dir sym : String) (gp : Nat) (c : List Instr) : IO Unit := do
  match object sym c gp with
  | .ok bytes => IO.FS.writeBinFile (dir ++ "/" ++ sym ++ ".o") bytes
  | .error e => throw (IO.userError e)

def main (args : List String) : IO Unit := do
  let [dir, raw] := args | throw (IO.userError "directory and GP required")
  let some gp := raw.toNat? | throw (IO.userError "invalid GP")
  emitObj dir "first" gp (code 0)
  emitObj dir "second" gp (code 1)
  emitObj dir "guarded" gp (code 15)
  emitObj dir "last_job" gp (code 65535)
  -- Fault injection in the generated ISA, then the same real x86 lowering.
  emitObj dir "overrun" gp <| (code 0).map fun
    | .basic (.li 19 256) => .basic (.li 19 257)
    | op => op
  emitObj dir "no_refund" gp <| (code 0).map fun
    | .basic (.st 19 20) => .basic (.li 20 0)
    | op => op
