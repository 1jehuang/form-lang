import FormLang.Stage2.SysCodegen

/-! Kernel-checked API regression tests and a native interpreter smoke test.
Run with `lake env lean --run scripts/SysCodegen.lean`. -/

open FormLang FormLang.Isa FormLang.SelfHost FormLang.Stage2.SysCodegen

example : Sys.gen codegen = SelfHost.Stage1.stage1 := codegen_gen
example : Sys.gen codegen 128 = SelfHost.Stage1.stage1 := codegen_gen 128
example : codegen ⟨128, .skip⟩ = ((), ⟨128, SelfHost.Stage1.stage1⟩) := codegen_run 128
example : CompilerSpec (Sys.gen codegen) := codegen_spec
example : assemble (compile (Sys.gen codegen)) =
    assemble (compile SelfHost.Stage1.stage1) := codegen_image

#print axioms FormLang.Stage2.SysCodegen.codegen_gen
#print axioms FormLang.Stage2.SysCodegen.codegen_spec
#print axioms FormLang.Stage2.SysCodegen.codegen_fixpoint

private def samples : List Stmt := [
  .basic (.li 3 7),
  .seq (.basic (.add 1 1 2)) (.basic (.sub 2 2 1)),
  .ifz 3 (.basic (.li 1 9)) (.basic (.li 2 10)),
  .whilenz 4 (.basic (.sub 4 4 1)),
  .asm [],
  .asm [.basic (.li 5 6), .jmp (-1)],
  SelfHost.Stage1.demoSrc,
  .seq (.asm []) (.ifz 1 (.whilenz 2 (.asm [])) (.asm [.jmp 1]))]

private def checkSample (s : Stmt) : Bool := Id.run do
  let input := ser s
  let initial : MSt := ⟨fun _ => 0,
    fun a => if IN ≤ a ∧ a < IN + input.length then input[a - IN]! else 0⟩
  let expected := assemble (compile s)
  match exec 100000 (Sys.gen codegen) initial with
  | none => return false
  | some (out, _) =>
    return (List.range expected.length).all fun i => out.mem (OUT + i) == expected[i]!

def main : IO Unit := do
  for (s, i) in samples.zipIdx do
    unless checkSample s do
      throw (IO.userError s!"Sys codegen interpreter regression failed: sample {i}")
  IO.println s!"Sys codegen: {samples.length} interpreter samples passed, exact source/image equality proved"
