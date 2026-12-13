import FormLang.Stage2.PrefixCheck

/-! Differential oracle for the Lean-free adapters. No use at build runtime. -/
open FormLang Front Stage2

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let tokens := lex (line.toList.map Char.toNat)
    let rest := PrefixCheck.scan 1 tokens
    if rest != (parseN tokens.length tokens).map Prod.snd then
      throw (IO.userError "scanner/parser discrepancy")
    IO.println (if rest.isSome then "yes" else "no")
