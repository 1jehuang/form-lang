import FormLang.Sys.KResident

/- `lake env lean --run scripts/kernel/Oracle.lean IN OUT [IN OUT ...]`
   Both paths are inputs. Never overwrite the transcript under test. -/
private def checkPair (input output : String) : IO Unit := do
  let raw ← IO.FS.readBinFile input
  let some bs := FormLang.Sys.KResident.oracle raw.data.toList
    | throw <| IO.userError s!"{input}: invalid resident transcript or acknowledgement"
  let expected := bs.toByteArray
  let actual ← IO.FS.readBinFile output
  if actual != expected then
    let mut i := 0
    while i < min actual.size expected.size && actual[i]! == expected[i]! do
      i := i + 1
    throw <| IO.userError s!"{output}: mismatch at byte {i} (expected {expected.size} bytes, got {actual.size})"

def main : List String → IO Unit
  | [input, output] => checkPair input output
  | input::output::rest => checkPair input output *> main rest
  | _ => throw <| IO.userError "usage: Oracle.lean IN OUT [IN OUT ...]"
