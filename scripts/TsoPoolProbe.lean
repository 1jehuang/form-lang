import FormLang.Sys.TsoPool

-- One snapshot per line: op, capacity, cursor, fromWord, frame, bitmap words.
-- Return address (0 for failure), next start, remaining bytes, full bitmap.
open FormLang.Sys FormLang.Sys.Tso FormLang.Sys.Tso.Pool

def probe (op n cursor w f : Nat) (bm : Array Nat) : String := Id.run do
  let m : Alloc.Mem := fun a => if a = 1 then cursor else bm[a-2]?.getD 0
  let change := match op with
    | 0 | 4 => alloc n w m
    | 5 => (carve n f m).map fun v => (cursor,1,v)
    | 2 => (take n w m).map fun g => (g,slot g,clear m g)
    | _ => if (op = 3 ∨ f < cursor) ∧ release n m f then some (f,slot f,mark m f) else none
  let (ret,post) := match change with
    | none => (0,m)
    | some (g,a,v) => (frameAddr 4096 g, Alloc.put m a v)
  let values := [ret,frameAddr 4096 (post 1),(n-post 1)*4096] ++
    (List.range (words n)).map fun j => post (2+j)
  return String.intercalate " " (values.map toString)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let op :: n :: cursor :: w :: f :: bm := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "malformed pool input")
    IO.println (probe op n cursor w f bm.toArray)
