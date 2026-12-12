import FormLang.Backend.X64
import FormLang.Backend.X64Sys

/-!
# `x64obj`: emit relocatable x86-64 ELF objects of `Sys` programs

`lake exe x64obj OUTDIR` writes, with Isa memory base 0 (word `a` is the quadword
at address `8 a`):

* `form_bulk_copy.o`: `void form_bulk_copy(uint64_t dst_word, uint64_t src_word, uint64_t n)`,
  the code of `bcompile bulkCopy8` (`Backend.X64Sys.bulkCopy8_x64`).
* `form_frame_zero.o`: `void form_frame_zero(uint64_t frame_word)`, zeroing the 4096
  bytes at `8 * frame_word`, the code of `bcompile frameZero8` (`frameZero8_x64`).
* `form_desc_write.o`: `void form_desc_write(uint8_t *p, uint64_t v)` (`p` 8-aligned),
  8/16/32-bit field stores and loads, the code of `compile descW` (`descW_x64`).
-/

open FormLang FormLang.Isa FormLang.Sys FormLang.Backend.X64

def emitObj (dir sym : String) (C : List Instr) : IO Bool := do
  match object sym C with
  | .error e => IO.eprintln s!"{sym}: {e}"; return false
  | .ok o =>
    IO.FS.writeBinFile s!"{dir}/{sym}.o" o
    IO.println s!"{sym}.o: {o.size} bytes"
    return true

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  let a ← emitObj dir "form_bulk_copy" (compile (gen Examples.bulkCopy))
  let b ← emitObj dir "form_frame_zero" (compile ByteMem.frameZeroW)
  let c ← emitObj dir "form_desc_write" (compile descW)
  return if a && b && c then 0 else 1
