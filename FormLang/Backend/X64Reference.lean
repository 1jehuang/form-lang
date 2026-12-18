import FormLang.Backend.X64
import FormLang.Sys.Encode

/-! Independent test oracles. Distinct ISA operands can have the same x86
    register home, so check the abstract image as well as the complete ELF. -/
namespace FormLang.Backend.X64
open Isa

def writeReference (dir : System.FilePath) (symbol : String) (code : List Instr)
    (gp : Nat := 0) : IO Unit := do
  let words := assemble code
  unless words.all (· < 2^64) do throw (IO.userError s!"{symbol}: ISA word exceeds 64 bits")
  let elf ← IO.ofExcept (object symbol code gp)
  IO.FS.writeBinFile (dir / s!"{symbol}.bin") ⟨(words.flatMap (le · 8)).toArray⟩
  IO.FS.writeBinFile (dir / s!"{symbol}.o") elf

end FormLang.Backend.X64
