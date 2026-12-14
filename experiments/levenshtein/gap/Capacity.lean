import FormLang.Hardware.TraceCapacity

open FormLang.Hardware.TraceCapacity

private def parse (arg : String) : IO Cut := do
  let [some demand, some width] := (arg.splitOn ":").map String.toNat?
    | throw (IO.userError "expected demand:width")
  if h : width > 0 then return ⟨demand, width, h⟩
  throw (IO.userError "width must be positive")

/-- Emit each independent floor and the floor after imposing all cuts. -/
def main (args : List String) : IO Unit := do
  let cuts ← args.mapM parse
  IO.println (String.intercalate " " ((cuts.map Cut.floor ++ [bound cuts]).map toString))

example : bound [Cut.mk 0 1 (by decide), Cut.mk 9 4 (by decide), Cut.mk 6 3 (by decide)] = 3 := by decide
