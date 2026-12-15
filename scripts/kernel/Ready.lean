import FormLang.Sys.KReadyX64

/- `lake env lean --run scripts/kernel/Ready.lean path/to/ready.o` -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: Ready.lean OUTPUT.o"
  match FormLang.Sys.KReady.X64.readyObject with
  | .error err => throw <| IO.userError err
  | .ok obj => IO.FS.writeBinFile path obj
