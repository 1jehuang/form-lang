import FormLang.Sys.KScrub
import FormLang.Backend.X64
open FormLang Isa Sys Backend.X64

/-- Pin the complete lowering, including both branch targets and SysV saves. -/
theorem scrub_x64 (gp : Nat) (h : gp < W64) :
    fnCode (compile (gen KScrub.scrub)) gp = .ok [
      .push 3, .push 5, .push 12, .push 13, .push 14, .push 15, .movI 15 gp,
      .movI 0 1, .movI 10 0, .lea 11 6 10, .lea 3 7 10,
      .test 11, .jz 10, .leaS 14 15 3, .st 14 10, .lea 3 3 0,
      .movR 14 11, .zero 13, .subR 14 0, .cmovb 14 13, .movR 11 14, .jmp (-10),
      .pop 15, .pop 14, .pop 13, .pop 12, .pop 5, .pop 3, .ret] := by
  unfold fnCode
  simp only [show ¬ gp ≥ W64 from Nat.not_le.mpr h, ↓reduceIte]
  rfl

def main (args : List String) : IO Unit := do
  let [path, raw] := args | throw (IO.userError "expected output.o GP_decimal")
  let some gp := raw.toNat? | throw (IO.userError "invalid GP")
  unless gp < 2^64 do throw (IO.userError "GP exceeds 64 bits")
  match object "form_scrub" (compile (gen KScrub.scrub)) gp with
  | .ok obj => IO.FS.writeBinFile path obj
  | .error e => throw (IO.userError e)
