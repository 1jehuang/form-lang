import FormLang.Experiments.MyersFused

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected an output directory")
  FormLang.Levenshtein.emitFiles dir
  FormLang.Levenshtein.Simd.emit dir
  FormLang.Levenshtein.Fused.append dir
  FormLang.Levenshtein.Windows.append dir
  FormLang.Levenshtein.Stagger.append dir
