import FormLang.Backend.X64KernelPrintCost

/-! Use the same offsets as the executable proof. Run after Seal and the
independent supervisor link check. Never execute the input image. -/
open FormLang.Backend.KernelPrint

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: PrintCheck.lean form-kernel.elf"
  let image ← IO.FS.readBinFile path
  unless admit image do throw <| IO.userError "linked kPuts or putByte bytes differ"
  let mut count := 0
  for (pos,code) in [(puts,scan), (putByte,emit)] do
    for i in [0:(code.flatMap encode).length] do
      let atByte := 4096+pos+i
      let altered := image.set! atByte ((image.get! atByte) ^^^ 1)
      if admit altered then throw <| IO.userError s!"accepted changed byte at {atByte}"
      count := count + 1
  IO.println s!"PASS: {count} linked kPuts and putByte bytes, all single-site controls rejected"
