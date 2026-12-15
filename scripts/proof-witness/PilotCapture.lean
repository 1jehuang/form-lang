import FormLang.Architecture.ServicePilotStoppedCapture
import FormLang.Architecture.ServicePilotStopExamples

/-! Offline comparisons only. The pipe harness measures byte streams, not
physical delivery or exactly how many trailing bytes reached the UART. -/
open FormLang.Architecture
open ServicePilotCapture (predict check)
open ServicePilotWireWindow (Bytes peer)
open ServicePilotMailExamples (regular maximum allSix)
open ServicePilotStopExamples (incFrame stale)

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
    unless check input seen tail && (ServicePilotStoppedCapture.predict input).isNone do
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
  -- A refused input is not just the absence of a success receipt. Check
  -- every paid reply, ticket and diagnostic byte. The last field checks
  -- a model prediction only: the failure diagnostic never prints a count.
  for (label,expected,n) in [("stale ack",stale,5), ("partial",[12,0,0],4),
      ("oversize",[13,1],4), ("missing ack",incFrame,5),
      ("missing last ack",(peer 6 regular).dropLast,7),
      ("wrong last ack",(peer 6 maximum).dropLast ++ [1],6)] do
    let input ← read dir (label ++ ".in")
    let seen ← read dir (label ++ ".out")
    unless input == expected && (predict input).isNone &&
        ServicePilotStoppedCapture.predict input == some (seen,[],n) do
      throw (IO.userError s!"{label}: model disagrees with stopped exchange")
    let matchesStop := ServicePilotStoppedCapture.check input
    for i in [:seen.length] do
      mutations := mutations + 1
      if matchesStop (flipByte seen i) [] then
        throw (IO.userError s!"{label}: accepted changed failure output at {i}")
    if matchesStop seen.dropLast [] || matchesStop (seen ++ [0]) [] || matchesStop seen extra then
      throw (IO.userError s!"{label}: accepted changed failure boundary")
    if label == "oversize" || label == "stale ack" || label == "wrong last ack" then
      unless ServicePilotStoppedCapture.check (input ++ extra) seen extra do
        throw (IO.userError s!"{label}: consumed bytes past decisive error")
  IO.println s!"PASS: 4 complete and 6 refused UART captures match Lean, {mutations} output mutations and boundary controls."
