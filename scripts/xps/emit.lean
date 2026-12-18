import FormLang.Experiments.XpsPage

open FormLang.Backend.X64 FormLang.Experiments.XpsPage

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: emit.lean OUTPUT.o"
  IO.FS.writeBinFile path (elfObj "form_page" ⟨bytes.toArray⟩)
