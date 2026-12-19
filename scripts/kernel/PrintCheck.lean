import FormLang.Backend.X64KernelPrintMemory

/-! Use the same offsets as the executable proof. Run after Seal and the
independent supervisor link check. Never execute the input image. -/
open FormLang.Backend.KernelPrint

private def parseRow (line : String) : Option Site.Row := do
  let definePC :: usePC :: ptr :: bytes ← (line.splitOn " ").mapM String.toNat? | none
  guard (bytes.all (· < 256))
  return ⟨definePC, usePC, ptr, bytes.map UInt8.ofNat⟩

private def checkRow (image : ByteArray) (r : Site.Row) : IO Nat := do
  unless Site.accepts image r do throw <| IO.userError s!"unverified literal at {r.definePC}"
  let state : State := ⟨puts, 32, 123, 0, 0, r.ptr, false, r.usePC+9, none, none,
    none, none, [], []⟩
  let steps := 23 * r.bytes.length + 14
  let stop := r.ptr + r.bytes.length
  let mem : Memory := fun a => if r.ptr ≤ a ∧ a ≤ stop then Site.data image a else none
  let some done := fileRun image mem steps state | throw <| IO.userError "print execution failed"
  unless done.pc == state.back && done.bp == state.bp && done.sp == 40 && done.ax == 0 &&
      done.port.reverse == r.bytes.flatMap packet &&
      done.reads.reverse == List.range' r.ptr (r.bytes.length+1) do
    throw <| IO.userError "unexpected linked print trace"
  let truncated : Memory := fun a => if a == stop then none else mem a
  if (fileRun image truncated steps state).isSome then
    throw <| IO.userError "printed an unterminated input"
  let mut count := 0
  for (start,len) in [(4096+r.definePC, 11), (4096+r.usePC, 9),
      (0x22000+(r.ptr-Site.ro), r.bytes.length+1)] do
    for i in [start:start+len] do
      if Site.accepts (image.set! i ((image.get! i) ^^^ 1)) r then
        throw <| IO.userError s!"accepted caller or literal mutation at {i}"
      count := count + 1
  return count

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: PrintCheck.lean form-kernel.elf"
  let image ← IO.FS.readBinFile path
  unless admit image do throw <| IO.userError "linked kPuts or putByte bytes differ"
  let mut count := 0
  for (pos,code) in [(puts,scan), (putByte,emit)] do
    for i in [0:(code.flatMap encode).length] do
      let atByte := 4096+pos+i
      let altered := image.set! atByte ((image.get! atByte) ^^^ 1)
      if admit altered then throw <| IO.userError s!"accepted changed byte at {atByte}"
      count := count + 1
  IO.println s!"PASS: {count} linked kPuts and putByte bytes, all single-site controls rejected"
  let report ← IO.Process.output {cmd := "python3", args := #["-B", "scripts/kernel/linked.py",
    "--print-sites", "--", path]}
  unless report.exitCode == 0 do throw <| IO.userError report.stderr
  let some rows := (report.stdout.trimAscii.toString.splitOn "\n").mapM parseRow
    | throw <| IO.userError "malformed source inventory"
  unless rows.length == 10 && (rows.map (·.usePC)).eraseDups.length == 6 &&
      (rows.map (·.definePC)).eraseDups.length == 10 do
    throw <| IO.userError "incomplete caller or reaching-definition inventory"
  let mut controls := 0
  for row in rows do controls := controls + (← checkRow image row)
  IO.println s!"PASS: 6 calls, 10 reaching definitions, {controls} caller/literal controls rejected"
