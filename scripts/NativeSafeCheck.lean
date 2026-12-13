import FormLang.Stage2.NativeSafeRun

/-! Diagnostic execution only. The runtime result is not imported as a theorem. -/
open FormLang.Stage2.NativeBootstrap

def main : IO Unit := do
  let fuel := 5229597
  unless checkCold fuel do
    throw (IO.userError s!"unsafe step or cold self-build exceeded {fuel} Form instructions")
  IO.println s!"Cold self-build halted safely within {fuel} Form instructions"
