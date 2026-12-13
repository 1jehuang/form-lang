import FormLang.Sys.KCarveX64
open FormLang Isa Sys Backend.X64

#print axioms Architecture.BootCarve.unique
#print axioms Architecture.BootCarve.comparison
#print axioms Architecture.BootCarve.allocator_exact
#print axioms KCarve.selected_code

def main (args : List String) : IO Unit := do
  match object "form_carve" KCarve.carveCode with
  | .ok obj => IO.FS.writeBinFile (args.headD "form_carve.o") obj
  | .error e => throw (IO.userError e)
