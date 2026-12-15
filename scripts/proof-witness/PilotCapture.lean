import FormLang.Architecture.ServicePilotCapture

/-! Offline comparisons only. The pipe harness measures byte streams, not
physical delivery or exactly how many trailing bytes reached the UART. -/
open FormLang.Architecture
open ServicePilotCapture (predict check)
open ServicePilotWireWindow (Bytes peer)
open ServicePilotMailExamples (regular maximum allSix)

private def read (dir : System.FilePath) (name : String) : IO Bytes := do
  return (← IO.FS.readBinFile (dir / name)).data.toList

private def flipByte (bs : Bytes) (i : Nat) : Bytes :=
  bs.set i (bs[i]! ^^^ 1)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a pilot capture directory")
  let dir := System.FilePath.mk path
  let extra ← read dir "suffix"
  if extra.isEmpty then throw (IO.userError "missing queued frame")
  let mut mutations : Nat := 0
  for (label,ps,tail) in [("normal",regular,[]), ("maximum",maximum,[]),
      ("all-six",allSix,[]), ("trailing",regular,extra)] do
    let input ← read dir (label ++ ".in")
    let seen ← read dir (label ++ ".out")
    unless input == peer 6 ps ++ tail do
      throw (IO.userError s!"{label}: peer bytes differ from the Lean regression")
    unless check input seen tail do
      throw (IO.userError s!"{label}: model disagrees with reply bytes, counter or suffix")
    -- Corrupt the greeting, every reply byte (including echoed tickets),
    -- and every byte of the hex counter and trailer independently.
    for i in [:seen.length] do
      mutations := mutations + 1
      if check input (flipByte seen i) tail then
        throw (IO.userError s!"{label}: accepted changed output at {i}")
    if check input seen.dropLast tail || check input (seen ++ [0]) tail ||
        check input seen (tail ++ [0]) then
      throw (IO.userError s!"{label}: accepted a changed stream boundary")
    let last := input.length - tail.length - 1
    if (predict (flipByte input last)).isSome then
      throw (IO.userError s!"{label}: accepted wrong final echo")
  for label in ["stale ack", "partial", "oversize", "missing ack"] do
    let input ← read dir (label ++ ".in")
    if (predict input).isSome then
      throw (IO.userError s!"{label}: unexpectedly accepted interrupted session")
  IO.println s!"PASS: 4 complete UART captures match Lean, 4 rejected windows, {mutations} output mutations and boundary controls."
