import FormLang.Stage2.NativeReboot

/-! Diagnostic execution only. The runtime result is not imported as a theorem. -/
open FormLang FormLang.Stage2 FormLang.Stage2.NativeBootstrap Backend.Rv64

private def checkImage (file : String) (expected : List Nat) : IO Unit := do
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some code := decodePayload bytes | throw (IO.userError s!"cannot decode {file}")
  unless code.map RInstr.encode == expected do
    throw (IO.userError s!"payload disagreement in {file}")
  -- Mutate the header, shorten the segment and insert a reserved opcode.
  for bad in [bytes.set 0 0, bytes.dropLast, bytes.set 0x5000 0] do
    if (decodePayload bad).isSome then throw (IO.userError "accepted malformed ELF or payload")
  IO.println s!"Decoded {file}: {code.length} words, malformed controls rejected"

def main (args : List String) : IO Unit := do
  let expected ← IO.ofExcept (Reloc.words seedCode)
  for file in "bootstrap/native.elf" :: args do checkImage file expected
  let fuel := 5229597
  unless checkMapped fuel do
    throw (IO.userError s!"unsafe step or cold self-build exceeded {fuel} Form instructions")
  IO.println s!"Cold self-build: RAM-only accesses and safe arithmetic, halted within {fuel} Form instructions"
