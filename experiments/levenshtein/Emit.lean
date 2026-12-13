import FormLang.Experiments.MyersSimd

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected an output directory")
  FormLang.Levenshtein.emitFiles dir
  FormLang.Levenshtein.Simd.emit dir
