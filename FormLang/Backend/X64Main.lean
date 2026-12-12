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
* `form_copy_from_user.o`: `uint64_t form_copy_from_user(uint64_t *dst, const uint64_t *src, uint64_t n)`,
  the leaf `ucCode` with its `__ex_table` fixup entry `ucTable` (`X64UserCopy.uc_x64`).
* Mutants the differential test must reject: `form_copy_from_user_mut_notable.o` (empty
  table) and `form_copy_from_user_mut_land.o` (landing on `ret`, skipping `mov rax, rdx`).
-/

open FormLang FormLang.Isa FormLang.Sys FormLang.Backend.X64

def emitBytes (dir sym : String) (r : Except String ByteArray) : IO Bool := do
  match r with
  | .error e => IO.eprintln s!"{sym}: {e}"; return false
  | .ok o =>
    IO.FS.writeBinFile s!"{dir}/{sym}.o" o
    IO.println s!"{sym}.o: {o.size} bytes"
    return true

def emitObj (dir sym : String) (C : List Instr) : IO Bool :=
  emitBytes dir sym (object sym C)

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  let a ← emitObj dir "form_bulk_copy" (compile (gen Examples.bulkCopy))
  let b ← emitObj dir "form_frame_zero" (compile ByteMem.frameZeroW)
  let desc ← emitObj dir "form_desc_write" (compile descW)
  let c ← emitBytes dir "form_copy_from_user" (objectLeaf "form_copy_from_user" ucCode ucTable)
  let d ← emitBytes dir "form_copy_from_user_mut_notable" (objectLeaf "form_copy_from_user" ucCode [])
  let e ← emitBytes dir "form_copy_from_user_mut_land"
    (objectLeaf "form_copy_from_user" ucCode [⟨4, 11, false⟩])
  return if a && b && desc && c && d && e then 0 else 1
