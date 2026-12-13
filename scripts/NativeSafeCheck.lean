import FormLang.Stage2.NativeReboot
import FormLang.Stage2.NativeBootBytes

/-! Diagnostic execution only. The runtime result is not imported as a theorem. -/
open FormLang FormLang.Stage2 FormLang.Stage2.NativeBootstrap Backend.Rv64

private def envelope (bytes : List UInt8) : Bool :=
  bootWords bytes == some (boot (RAM+0x800)) && handlerWords bytes == some handler &&
  tableWords bytes == some (pageTables.toList.flatMap fun x => [x,0])

private def checkImage (file : String) (expected : List Nat) : IO Unit := do
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some code := decodePayload bytes | throw (IO.userError s!"cannot decode {file}")
  unless code.map RInstr.encode == expected do
    throw (IO.userError s!"payload disagreement in {file}")
  unless envelope bytes do throw (IO.userError s!"boot, trap or table disagreement in {file}")
  for offset in [0x1000, 0x1800, 0x2008] do
    if envelope (bytes.set offset (bytes[offset]! ^^^ 1)) then
      throw (IO.userError s!"missed boot segment corruption at {offset}")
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
