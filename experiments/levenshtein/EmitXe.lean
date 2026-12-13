import FormLang.Experiments.XeMasks
open FormLang.XeMasks

def main : IO Unit := do
  for op in body do IO.println (render op)
