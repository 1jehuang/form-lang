import FormLang.Experiments.LevContestIO
import FormLang.Experiments.LevContestKernel
open FormLang.LevContest

def main : IO Unit := do
  IO.print (".intel_syntax noprefix\n" ++ driver ++ kernel ++ "\n.section .note.GNU-stack,\"\",@progbits\n")
