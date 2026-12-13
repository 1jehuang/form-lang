import FormLang.Stage2.NativeBootstrap

/-! Reference generation only. Neither self-hosted generation calls Lean. -/
open FormLang FormLang.Isa FormLang.Stage2.NativeBootstrap FormLang.Backend.Rv64

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: NativeSeed.lean OUTDIR")
  let code := compile program
  IO.println s!"Compiler: {code.length} Form instructions, {source.length} source bytes"
  unless (Front.parseString source).map SelfHost.ser == some (SelfHost.ser program) do
    throw (IO.userError "native source roundtrip failed")
  let img ← IO.ofExcept (image code)
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/native.txt" source
  IO.FS.writeBinFile s!"{dir}/native.elf" (elf img)
