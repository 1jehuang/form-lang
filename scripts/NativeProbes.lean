import FormLang.Stage2.NativeBootstrap

/-! Independent non-self reference images for the guest compiler. -/
open FormLang FormLang.Isa FormLang.Stage2 FormLang.Backend.Rv64

private def constants : List Instr :=
  let xs := (List.range 64).flatMap fun i => [2^i, 2^i-1, 2^i+1, 2^i+2047, 2^i+2048]
  let values := xs ++ xs.map (fun n => 2^64-1-n)
  values.zipIdx.map fun (x,i) => .basic (.li (i%27) x)

private def jumps : List Instr :=
  -- 1023 forward and 1024 backward in native words. All filler has width 1.
  [.bz 0 1023, .jmp 1024] ++ List.replicate 1021 (.basic .fence) ++
    [.jmp (-1023), .bz 26 (-1024), .jmp 1]

private def examples : List (String × Stmt) :=
  [("empty",.skip), ("constants",.asm constants), ("branches",.asm jumps),
   ("loop", .seq (.basic (.li 0 1)) (.whilenz 0 (.basic (.li 0 0)))),
   ("registers",.asm ((List.range 27).flatMap fun r =>
     [.basic (.add r r r), .basic (.sub r r r), .basic (.st r r), .basic (.ld r r)]))]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: NativeProbes.lean DIR")
  IO.FS.createDirAll dir
  for (name, p) in examples do
    let img ← IO.ofExcept (image (compile p))
    IO.FS.writeFile s!"{dir}/{name}.txt" (toText p ++ "\n")
    IO.FS.writeBinFile s!"{dir}/{name}.elf" (elf img)
