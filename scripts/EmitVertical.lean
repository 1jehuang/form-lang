import FormLang.Levenshtein

/-- Development output. The build checks these bytes again before linking. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: EmitVertical.lean OUT.bin")
  IO.FS.writeBinFile path ⟨FormLang.Levenshtein.verticalCall.bytes.toArray⟩
