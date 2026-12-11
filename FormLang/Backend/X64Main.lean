import FormLang.Backend.X64
import FormLang.Sys.Examples

/-!
# `x64obj`: emit relocatable x86-64 ELF objects of `Sys` programs

`lake exe x64obj OUTDIR` writes `form_bulk_copy.o`, exporting
`void form_bulk_copy(uint64_t dst_word, uint64_t src_word, uint64_t n)` (SysV),
with Isa memory base 0: word `a` is the quadword at address `8 a`.
-/

open FormLang FormLang.Isa FormLang.Sys FormLang.Backend.X64

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  match object "form_bulk_copy" (compile (gen Examples.bulkCopy)) with
  | .error e => IO.eprintln e; return 1
  | .ok o =>
    IO.FS.writeBinFile s!"{dir}/form_bulk_copy.o" o
    IO.println s!"form_bulk_copy.o: {o.size} bytes"
    return 0
