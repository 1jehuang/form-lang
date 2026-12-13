import FormLang.Sys.KProcess
import FormLang.Backend.X64
open FormLang Isa Sys Sys.KProcess

private def writeObj (dir name : String) (ops : List Instr) : IO Unit := do
  match Backend.X64.object name ops 0x10000000 with
  | .ok bytes => IO.FS.writeBinFile (dir ++ "/" ++ name ++ ".o") bytes
  | .error e => throw (IO.userError e)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  for i in List.finRange 4 do
    for (o, name) in [(Op.stage,"stage"), (.finish,"finish"), (.exit,"leave"), (.reap,"reap")] do
      writeObj dir s!"kp_{name}{i.val}" (code i o)
    writeObj dir s!"kp_ready{i.val}" (compile (gen (eligible i)))
  -- Negative controls: same branch offsets and ABI as the production routine.
  let ops := code 0 .finish
  writeObj dir "broken_copy" <| ops.map fun
    | .basic (.st 19 21) => .basic (.li 21 0)
    | x => x
  writeObj dir "broken_publish" <| ops.map fun
    | .basic (.li 16 0) => .basic (.li 16 1)
    | x => x
