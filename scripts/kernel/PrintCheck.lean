import FormLang.Backend.X64KernelPrintFrame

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

/-- None of these edits touches a literal or either of the two snippets
validated by Site.accepts. They specifically exercise the missing middle,
frame, entry, and CFG checks, separately from the supervisor link pin. -/
private def edits : List (String × Nat × UInt8 × UInt8) := [
  ("wrong prologue",0xd47,0x10,0x20),
  ("uninitialized first load",0xd4f,0xf8,0xf0),
  ("outside frame",0xd4b,0xf8,0xe8),
  ("partial slot overlap",0xd4b,0xf8,0xf7),
  ("unknown opcode",0xd69,0x48,0x90),
  ("intervening CALL target",0xd71,0x3b,0x3c),
  ("near branch into displacement",0xdef,0xe7,0xe8),
  ("branch bypasses reload",0xdef,0xe7,0xeb),
  ("possible alias through cursor",0xfcb,0x78,0xa8),
  ("intervening local overwrite",0xfed,0xd8,0xf0),
  ("short branch bypasses definition",0x133b,0x2c,0x0b),
  ("back edge into instruction",0x150e,0xb3,0xb4),
  ("near back edge into instruction",0x15bd,0x01,0x02),
  ("broken return",0x17ff,0xc3,0xca)]

private def checkCallers (image : ByteArray) (rows : List Site.Row) : IO Unit := do
  unless Caller.check image rows do throw <| IO.userError "caller proof check failed"
  let mut blocks := 0
  let mut states := 0
  let mut hits := 0
  for b in Caller.bodies do
    let some pcs := b.scan image | throw <| IO.userError "incomplete caller disassembly"
    let some ns := b.table image rows | throw <| IO.userError "incomplete caller states"
    let visited := (ns.map (·.pc)).eraseDups
    unless visited.length == pcs.length && pcs.all (visited.contains ·) do
      throw <| IO.userError s!"missed caller PC in {b.first}"
    blocks := blocks + pcs.length
    states := states + ns.length
    hits := hits + (ns.filter (Caller.prints image)).length
  unless (blocks,states,hits) == (580,1150,21) do
    throw <| IO.userError s!"unexpected coverage: {blocks} blocks, {states} states, {hits} calls"
  -- Changes to an irrelevant immediate may pass the effect checker. This
  -- is deliberately not a second image pin or an oracle for port output.
  unless image.get! (4096+0xd6c) == 10 && Caller.check (image.set! (4096+0xd6c) 11) rows do
    throw <| IO.userError "spurious caller refusal for an overwritten register"
  for (name,pc,before,after) in edits do
    unless image.get! (4096+pc) == before do throw <| IO.userError s!"wrong edit site: {name}"
    let changed := image.set! (4096+pc) after
    unless rows.all (Site.accepts changed) do throw <| IO.userError s!"not isolated: {name}"
    if Caller.check changed rows then throw <| IO.userError s!"accepted caller edit: {name}"
  -- Deleting either of two definitions of the same literal must still fail.
  for r in rows do
    if Caller.check image (rows.filter (·.definePC != r.definePC)) then
      throw <| IO.userError s!"missed omitted origin {r.definePC}"
  -- The banner uses the right slot but is always overwritten before the
  -- shared refusal call. Individually valid snippets cannot justify this row.
  let some banner := rows.find? (·.definePC == 0xdb4) | throw <| IO.userError "missing banner"
  let dead := {banner with usePC := 0x12da}
  unless Site.accepts image dead && !Caller.check image (dead::rows) do
    throw <| IO.userError "failed to isolate dead reaching definition"
  IO.println s!"PASS: {blocks} caller blocks, {states} states, {hits} tagged calls, {edits.length} isolated byte edits, {rows.length} omissions and a dead origin rejected"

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
  checkCallers image rows
  let mut controls := 0
  for row in rows do controls := controls + (← checkRow image row)
  IO.println s!"PASS: 6 calls, 10 reaching definitions, {controls} caller/literal controls rejected"
