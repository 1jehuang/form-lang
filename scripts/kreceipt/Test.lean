import FormLang.Backend.X64Receipt

open FormLang.Backend.X64.Receipt

private def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw <| IO.userError why

private def bytes (s : String) := s.toUTF8.data.toList

private def controls (b : ByteArray) : IO Unit := do
  let mut count := 0
  for (off,bs) in spans do
    let got := b.extract off (off + bs.length)
    check (got.data.toList == bs) s!"bad span at file offset {off}: got {got.data}, expected {bs}"
    for j in [:bs.length] do
      let i := off + j
      let corrupt := b.set! i (b[i]! ^^^ 1)
      check (!accept corrupt) s!"accepted corruption at {i}"
      count := count + 1
  check (!accept (b.extract 0 0x191c1)) "accepted truncated final LOAD"
  -- Input is mutable, not part of the reporting code or slot identity.
  check (accept (b.set! 0x8000 (b[0x8000]! ^^^ 1))) "pinned mutable input"
  IO.println s!"{spans.length} linked spans, {count} single-byte corruptions rejected"

private def wire (image : ByteArray) : IO Unit := do
  let some p := program image | throw <| IO.userError "trace did not decode"
  let row := "0000000000201000 0000000000000001 00000000000000af \n"
  let nul := "0000000000202000 0000000000000000 0000000000000000 \n"
  let done := "FORM BOOT DONE\n"
  check (hexLoop 16 0x0123456789abcdef == bytes "0123456789abcdef ") "ROL or alphabet"
  check (finish true == (bytes done,.halt 16)) "done"
  let golden := bytes (row ++ nul ++ done)
  check (linkedPair image (some 175) none == some golden) "wire golden"
  -- These still decode, but change the serial result. Never substitute
  -- successful decoding for the complete offset/operand check.
  for (off,byte) in [(0x2014,15),(0xa021,0x20),(0x1d94,88)] do
    let bad := image.set! off byte
    check (!accept bad && (linkedPair bad (some 175) none).any (· != golden)) s!"mutation {off}"
  let redirect := image.set! 0x139e 0x6d -- exitNe now jumps to yielded
  check (!accept redirect && (program redirect).any (fun q =>
    q.run ⟨14,0x202000,0,0⟩ == ([],.ret))) "exception redirect"
  for v in [32,128] do
    check (p.run ⟨v,0x201000,2,256⟩ == ([],.ret)) "silent vector"
  for v in [0,6,13,14,127,130,0xffffffffffffffff] do
    check (p.run ⟨v,0x202000,0xdead,0xbeef⟩ == (bytes nul,.ret)) "exception leak"
  for (ok,value) in [(0,1),(0,255),(1,256),(2,0),(0xffffffffffffffff,0),(1,0xffffffffffffffff)] do
    check (p.run ⟨129,0x201000,ok,value⟩ == (bytes "FORM BOOT FAIL\n",.halt 17)) "bad exit"
  for i in [:256] do
    let a := some (UInt8.ofNat i)
    let b := some (UInt8.ofNat (255-i))
    check ((linkedPair image a b).bind readPair == some (a,b)) s!"roundtrip {i}"
  check (transmit (fun _ => [0,1,32]) 0 golden == some (golden.map (0x3f8, ·))) "COM1 writes"
  check (transmit (fun i => if i == 118 then [0] else [32]) 0 golden == none) "last poll stalls"
  for bad in [nul ++ row ++ done, row ++ row ++ done, row ++ nul, row ++ nul ++ done ++ "\n",
      row.replace " \n" "\n" ++ nul ++ done, row.replace "af" "AF" ++ nul ++ done,
      row.replace "af" "gg" ++ nul ++ done, row ++ nul.replace "0 \n" "1 \n" ++ done,
      row.replace "00af" "0100" ++ nul ++ done, row ++ nul ++ "FORM BOOT FAIL\n"] do
    check (readPair (bytes bad) == none) s!"accepted malformed wire: {bad}"
  check (poll 0x41 [0,1,0x80] == none && poll 0x41 [0,1,0xa0] == some (0x3f8,0x41)) "poll"
  IO.println "paired golden, all byte values, silent/abort/failure and framing controls passed"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected paired ELF path"
  let b ← IO.FS.readBinFile path
  controls b
  check (accept b) "reporting slice rejected"
  wire b
