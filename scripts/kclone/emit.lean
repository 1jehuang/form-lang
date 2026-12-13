import FormLang.Sys.KClone
import FormLang.Backend.X64
open FormLang Isa Sys.KClone Backend.X64

private def writeObj (dir sym : String) (gp : Nat) (ops : List Instr) : IO Unit := do
  match object sym ops gp with
  | .ok bytes => IO.FS.writeBinFile (dir ++ "/" ++ sym ++ ".o") bytes
  | .error msg => throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let dir :: base :: words :: opts := args | throw (IO.userError "DIR GP WORDS [test]")
  let some gp := base.toNat? | throw (IO.userError "expected decimal GP")
  let some cap := words.toNat? | throw (IO.userError "expected decimal word count")
  unless gp % 8 == 0 && gp < 2^64 && gp + 8 * cap ≤ 2^64 do
    throw (IO.userError "unaligned or wrapping arena")
  let ops := code cap
  writeObj dir "form_kclone" gp ops
  if opts == ["test"] then
    for r in [16,17,18,19,20,21,5] do
      writeObj dir s!"skip{r}" gp <| ops.map fun
        | .basic (.sub rd a b) =>
          if rd == r && a != 18 && (rd != 5 || b == 5) && (rd < 20 || a == 2) then
            .basic (.li rd 0)
          else .basic (.sub rd a b)
        | op => op
    writeObj dir "drop_store" gp <| ops.map fun
      | .basic (.st 19 21) => .basic (.li 21 0)
      | op => op
