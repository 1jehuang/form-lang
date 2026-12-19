import Lean
import FormLang.Stage2.NativeReject
import FormLang.Stage2.Bootstrap

/-! Executable gate for dynamic native output. Run after building NativeCompiler:
`lake env lean --run scripts/NativeCompiler.lean test OUTPUT_DIRECTORY`.
No expected native bytes are supplied to the Sys translator.
-/

open FormLang Isa Stage2 Stage2.NativeCompiler Backend.Rv64

open Lean in
run_meta do
  for n in #[``NativeEncoding.pack_exec, ``NativeEncoding.word_run,
             ``NativeEncoding.word_exec, ``NativeFormat.rType_arith,
             ``NativeFormat.iType_arith, ``NativeProof.template_correct,
             ``NativeRuntime.codegen_run, ``NativeRuntime.reference,
             ``NativeRuntime.fetched, ``NativeRuntime.translator_fetched,
             ``NativeRuntime.accepted_iff, ``NativeRuntime.translator_rejects,
             ``NativeRuntime.total] do
    let axioms ← collectAxioms n
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved native encoder axiom in {n}: {ax}"
    logInfo m!"Native encoder audit: {n}: {axioms}"

def INPUT : Nat := NativeRuntime.inputBase
def OUTPUT : Nat := NativeRuntime.outputBase

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def runRaw (ws : List Nat) (records : Nat) : IO (Nat × List Nat) := do
  require (ws.length == 4 * records) "truncated or trailing Form instruction words"
  require (INPUT + ws.length ≤ OUTPUT) "native compiler input overlaps output"
  let st : MSt := ⟨fun r => if r = 1 then INPUT else if r = 2 then OUTPUT else
    if r = 10 then records else 0, loadImg (fun _ => 0) INPUT ws⟩
  match Sys.run codegen st 1000000 with
  | none => throw (IO.userError "native encoder exhausted interpreter fuel")
  | some (s, _) =>
    require (s.regs 2 ≥ OUTPUT && s.regs 2 ≤ OUTPUT + 4 * records + 1) "invalid native output cursor"
    return (s.regs 12, (List.range (s.regs 2 - OUTPUT)).map fun n => s.mem (OUTPUT + n))

private def translate (c : List Instr) : IO (List Nat) := do
  let (status, ws) ← runRaw (assemble c) c.length
  require (status == 0) "supported input was rejected"
  match lower c with
  | .error e => throw (IO.userError e)
  | .ok expected =>
    require (ws == expected) s!"native word mismatch: got {ws}, expected {expected}"
    return ws

private def demo : List Instr :=
  [.basic (.li 0 2047), .basic (.add 0 0 0), .basic (.li 1 2), .basic (.add 0 0 1),
   .basic (.li 2 0), .basic (.li 3 1), .basic (.sub 4 2 3), .basic (.li 5 64)] ++
  "NATIVE\n".toList.flatMap (fun ch =>
    [.basic (.li 26 ch.toNat), .basic (.add 26 26 4), .basic (.st 5 26),
     .basic (.ld 25 5), .basic (.st 0 25)]) ++ [.basic .fence]

private def writeNative (dir : String) (ws : List Nat) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile s!"{dir}/payload.rv32" ⟨(words32 ws).toArray⟩
  -- The existing boot monitor and ELF container remain stage-0 host infrastructure.
  -- Only the runtime-produced native words become this image's payload.
  match image [] with
  | .error e => throw (IO.userError e)
  | .ok shell =>
    let img := shell.extract 0 0x4000 ++ ⟨(words32 ws).toArray⟩
    IO.FS.writeBinFile s!"{dir}/payload.elf" (elf img)

-- Match scripts/rv64_guest.py: explicit override, system install, then a local install.
private def qemuCommand : IO String := do
  if let some cmd ← IO.getEnv "QEMU" then
    if !cmd.isEmpty then return cmd
  let name := "qemu-system-riscv64"
  for dir in System.SearchPath.parse ((← IO.getEnv "PATH").getD "") do
    if ← (dir / name).pathExists then return name
  if let some home ← IO.getEnv "HOME" then
    let localPath := System.FilePath.mk home / ".local/qemu-rv/usr/bin" / name
    if !home.isEmpty && (← localPath.pathExists) then return localPath.toString
  throw (IO.userError s!"{name} not found; set QEMU to the executable path")

private def qemuGate (dir : String) : IO Unit := do
  let qemu ← qemuCommand
  let out ← IO.Process.output {cmd := "timeout", args := #["20", qemu,
    "-M", "virt", "-bios", "none", "-nographic", "-icount", "shift=0",
    "-kernel", s!"{dir}/payload.elf"]}
  require (out.exitCode == 0) s!"QEMU failed ({out.exitCode}): {out.stdout}{out.stderr}"
  require (out.stdout.startsWith "NATIVE\n") s!"native payload UART mismatch: {out.stdout}"
  require ((out.stdout.splitOn "[rv64] instret=").length == 2) "native payload did not reach the monitor"
  require (!((out.stdout.splitOn "FAULT").length > 1)) s!"native payload fault: {out.stdout}"
  IO.println "PASS: runtime-produced RV64 payload executed in QEMU and printed NATIVE"

private def readWords (path : String) : IO (List Nat) := do
  let b ← IO.FS.readBinFile path
  require (b.size % 32 == 0) "Form image is not a complete four-word instruction stream"
  return (List.range (b.size / 8)).map fun i =>
    (List.range 8).foldr (fun k n => b[8*i+k]!.toNat + 256*n) 0

/-- No reference encoder or assembler supplies the translation output here. -/
private def translateFile (source dir : String) : IO Unit := do
  let ws ← readWords source
  let (status, native) ← runRaw ws (ws.length / 4)
  require (status == 0) "runtime native translator rejected input; partial output not published"
  writeNative dir native
  IO.println s!"PASS: runtime translated {ws.length / 4} input records into {native.length} native words"

private def translatorElf (source dir : String) : IO Unit := do
  let ws ← readWords source
  require (INPUT + ws.length ≤ OUTPUT) "native compiler input overlaps output"
  let entry := NativeRuntime.translator
  let .ok img := image (compile entry) | throw (IO.userError "cannot lower native translator")
  IO.FS.createDirAll dir
  IO.FS.writeBinFile s!"{dir}/translator.elf" (elf img)
  IO.FS.writeFile s!"{dir}/translator.layout"
    s!"{wordPA INPUT} {wordPA OUTPUT} {wordPA (OUTPUT-1)} {wordPA (OUTPUT-2)} {OUTPUT} {wordPA (INPUT-1)}\n"

private def selftest (dir : String) : IO Unit := do
  let mut cases := 0
  for d in [0, 1, 13, 26] do
    for a in [0, 2, 12, 26] do
      for b in [0, 3, 17, 26] do
        discard <| translate [.basic (.add d a b), .basic (.sub d a b)]
        cases := cases + 2
      discard <| translate [.basic (.ld d a), .basic (.st d a)]
      cases := cases + 2
    for n in [0, 1, 127, 128, 1023, 2047] do
      discard <| translate [.basic (.li d n)]
      cases := cases + 1
  discard <| translate []
  discard <| translate [.basic .fence]
  let bad := [[0,0,2048,0], [0,27,0,0], [0,0,0,1],
    [1,0,0,27], [2,0,27,0], [3,0,0,1], [4,27,0,0],
    [5,1,0,0], [5,0,1,0], [5,0,0,1], [6,0,0,0], [7,0,0,0], [8,0,0,0], [99,0,0,0]]
  for ws in bad do
    let (status, out) ← runRaw ws 1
    require (status == 1 && out.isEmpty) s!"invalid record accepted: {ws} -> {out}"
  let (status, partialOutput) ← runRaw [0,0,65,0, 99,0,0,0, 0,0,66,0] 3
  require (status == 1 && partialOutput.length == 1) "error must retain only an unexecutable partial prefix"
  let ws ← translate demo
  writeNative dir ws
  IO.println s!"PASS: {cases + 2} dynamic instruction cases, empty image, {bad.length + 1} negative controls"
  IO.println s!"PASS: demo translated {demo.length} serialized instructions into {ws.length} native words"
  qemuGate dir

def main (args : List String) : IO Unit := do
  match args with
  | ["test", dir] => selftest dir
  | ["emit", dir] => writeNative dir (← translate demo)
  | ["source", path] => IO.FS.writeFile path (Stage2.toText (.asm demo) ++ "\n")
  | ["translate", source, dir] => translateFile source dir
  | ["check-qemu", dir] => qemuGate dir
  | ["translator-elf", source, dir] => translatorElf source dir
  | _ => throw (IO.userError "usage: test DIR | emit DIR | source PATH | translate FORM.bin DIR | check-qemu DIR | translator-elf FORM.bin DIR")
