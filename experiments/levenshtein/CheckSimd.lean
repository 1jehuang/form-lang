import FormLang.Experiments.MyersSimd

/- Smoke-test the portable interpreter independently of the x86 lowering.
   Each lane holds the equality bits for a different single-byte pattern.
   Read the low bit of the final vertical difference to recover the score. -/
open FormLang.Levenshtein.Simd

def initial : State where
  regs := fun _ _ => 0
  text := fun second i => if second then 98 else if i == 0 then 97 else 99
  cursor := fun _ => 0
  table := fun c i => if c == 97 + i.val.toUInt8 then 1 else 0
  carry := fun _ _ => 0
  offset := 0
  result := fun _ _ => 0

def main : IO Unit := do
  let p := sysLoop true true true
  let empty := p.eval 0 initial
  let s := p.eval 2 initial
  for i in List.finRange 4 do
    unless empty.result 0 i == ~~~(0 : UInt64) && empty.result 1 i == 0 do
      throw (IO.userError "empty text initialization failed")
    let score := fun (a b : Fin 4) => 2 + (s.result a i &&& 1) - (s.result b i &&& 1)
    unless score 0 1 == (if i == 0 || i == 2 then 1 else 2) &&
           score 2 3 == (if i == 1 then 1 else 2) do
      throw (IO.userError s!"lane {i} mismatch")
  let block := (asmLoop true true false).eval 2 initial
  unless block.offset == 8 && block.cursor true == 2 && block.cursor false == 2 do
    throw (IO.userError "carry layout mismatch")
