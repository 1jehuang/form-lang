import FormLang.Stage2.Bootstrap
import FormLang.Backend.Rv64

/-! Writes the bootstrap artifacts into a directory:
* `seed.elf`: `pipeline` (front ⨾ stage1) compiled by stage 0 and lowered to RV64.
* `stage1.txt`: stage 1 source text. `expected.bin`: `assemble (compile stage1)`, 8-byte LE words.
* `stage1.ser`: serialized input for checking the independent host adapter.
* `layout.env`: physical addresses for the host script.
and checks the `exec` interpreter self-compile (`selfRun`) against `expected.bin`. -/

open FormLang FormLang.Isa FormLang.Stage2 FormLang.Backend.Rv64 FormLang.SelfHost FormLang.SelfHost.Stage1

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  unless toText_ok do IO.eprintln "toText/parse roundtrip FAILED"; return 1
  unless (Front.parseString pipelineText).map ser == some (ser pipeline) do
    IO.eprintln "full compiler text roundtrip FAILED"; return 1
  IO.FS.writeFile s!"{dir}/pipeline.txt" pipelineText
  IO.FS.writeBinFile s!"{dir}/compiler.bin" ⟨((assemble (compile pipeline)).flatMap (le · 8)).toArray⟩
  let exp := assemble (compile stage1)
  match image (compile pipeline) with
  | .error e => IO.eprintln e; return 1
  | .ok img => IO.FS.writeBinFile s!"{dir}/seed.elf" (elf img)
  IO.FS.writeFile s!"{dir}/stage1.txt" stage1Text
  IO.FS.writeBinFile s!"{dir}/stage1.ser" ⟨((ser stage1).flatMap (le · 8)).toArray⟩
  IO.FS.writeBinFile s!"{dir}/expected.bin" ⟨(exp.flatMap (le · 8)).toArray⟩
  IO.FS.writeFile s!"{dir}/layout.env"
    s!"TXT_PA={wordPA Front.TXT}\nOUT_PA={wordPA OUT}\nLENW_PA={wordPA LENW}\nOUT={OUT}\n"
  let t0 ← IO.monoMsNow
  match selfRun 100000000 with
  | none => IO.eprintln "exec: out of fuel"; return 1
  | some ws =>
    let ok := ws == exp
    IO.println s!"exec interpreter: stage1(ser stage1) {if ok then "==" else "!="} assemble(compile stage1) ({exp.length} words, {(← IO.monoMsNow) - t0} ms)"
    return if ok then 0 else 1
