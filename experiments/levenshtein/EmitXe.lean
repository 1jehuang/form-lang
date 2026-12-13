import FormLang.Experiments.XeMasks
open FormLang.XeMasks

private def emit (name : String) (ops : List Instr) : IO Unit := do
  IO.println s!"@{name}"
  for op in ops do IO.println (render op)

def main (args : List String) : IO Unit := do
  emit "Form packed" packed
  if args == ["--tune"] then
    for predicated in [false, true] do
      for fused in [false, true] do
        for rev in [false, true] do
          for schedule in [:3] do
            for stride in [1, 3, 5, 15] do
              emit s!"{predicated}-{fused}-{rev}-{schedule}-{stride}"
                (variant fused predicated rev schedule stride)
  else
    emit "Form xe!" body
