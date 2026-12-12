import FormLang.Sys.KGuest
import FormLang.Sys.KScrub
import FormLang.Backend.X64
open FormLang Isa Sys Backend.X64

-- Return status and value in the two SysV integer result registers.
-- r4 and r5 live in r8 and r9. Keep the standard prologue and epilogue.
def invokeObject : Except String ByteArray := do
  let tail := [.movR 0 8, .movR 2 9] ++ epi ++ [.ret]
  let body ← lowerA (compile (gen KGuest.guest)) tail
  return elfObj "form_invoke" (← encodeAll (pro 0 ++ body))

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  for (name, result) in [("invoke",invokeObject),
    ("reset",object "form_reset" (compile (gen KScrub.scrub)))] do
    match result with
    | .error s => throw (IO.userError s)
    | .ok o => IO.FS.writeBinFile s!"{dir}/{name}.o" o
