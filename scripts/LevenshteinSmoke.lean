import FormLang.Levenshtein
open FormLang.Levenshtein

def main : IO Unit := do
  for (a,b,expected) in [([],[],0), ([],[0,255],2), ([42],[],1),
      ([0,255],[255,0],2), ([0,0,0],[0,1],2),
      ("kitten".toUTF8.data.toList,"sitting".toUTF8.data.toList,3)] do
    unless runDistance a b == expected do throw (IO.userError "distance mismatch")
  let table := Schedule.runNine fun i => List.replicate i.val 255
  unless table.length == 36 do throw (IO.userError "bad output count")
  for j in [:9] do
    for i in [:j] do
      unless table.lookup (i,j) == some (j-i) do throw (IO.userError "bad distance table")
