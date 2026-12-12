import FormLang.Sys.KCarve
import FormLang.Backend.X64
open FormLang Isa Sys Backend.X64

def main (args : List String) : IO Unit := do
  match object "form_carve" (compile (gen KCarve.carve)) with
  | .ok obj => IO.FS.writeBinFile (args.headD "form_carve.o") obj
  | .error e => throw (IO.userError e)
