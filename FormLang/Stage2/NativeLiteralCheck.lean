import FormLang.Stage2.NativeLiteralProof

/-! Differential test of the actual Sys emitter at signed, digit and width
boundaries. Run `lake env lean --run FormLang/Stage2/NativeLiteralCheck.lean`. -/
open FormLang Isa Stage2 Backend.Rv64

def main : IO Unit := do
  let code := compile (Sys.gen NativeLiteral.emit)
  let .ok ws := lower code | throw (IO.userError "cannot lower literal emitter")
  let xs := (List.range 64).flatMap fun i => [2^i,2^i-1,2^i+1,2^i+2048,2^i+2047]
  let xs := xs ++ [0x123456789abcdef0,0xabcdef0123456789]
  for x in xs ++ xs.map (fun n => 2^64-1-n) do
    let d := x%27
    let s : MSt := ⟨fun r => if r = 4 then d else if r = 5 then x else r+100, fun a => a+23⟩
    let some (t,_) := Sys.run NativeLiteral.emit s 10000 | throw (IO.userError s!"fuel exhausted: {x}")
    let expected := li (5+d) x
    let p := s.regs 2
    let stop := p + expected.length
    unless t.regs 2 == stop && t.mem (p-1) == s.mem (p-1) && t.mem stop == s.mem stop do
      throw (IO.userError s!"cursor or adjacent memory clobbered: {x}")
    let actual := (List.range expected.length).map fun i => t.mem (p+i)
    unless actual == expected do throw (IO.userError s!"{x}: {actual} vs {expected}")
    for r in [0,1,4,10,11,12,21,22,23,24,25,26] do
      unless t.regs r == s.regs r do throw (IO.userError s!"{x}: clobbered register {r}")
  IO.println s!"PASS: {xs.length*2} literal cases ({code.length} Form instructions, {ws.length} RV words)"
