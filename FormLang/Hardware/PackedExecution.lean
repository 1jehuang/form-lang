import FormLang.Hardware.X86Leaf
import FormLang.Hardware.PackedOperands

namespace FormLang.Hardware.PackedExecution
open PackedOperands RegisterFile

/-- VEX.128 integer packed add is AVX; its VEX.256 form requires AVX2. Both
need the OS-enabled XMM/YMM context. Baseline as in PackedDecode.Features. -/
def allowed (f : PackedDecode.Features) : Op → Bool
  | .legacy .. => f.sse2
  | .vex wide .. => f.avx && f.osxsave && f.xmmState && f.ymmState && (!wide || f.avx2)

def execute (f : PackedDecode.Features) (bs : List UInt8) (s : Vectors) : Except X86Leaf.Refusal Vectors :=
  match decode bs with
  | none => .error .unsupported
  | some op => if allowed f op then .ok (effect s op) else .error .unavailable

theorem all_encodings (f : PackedDecode.Features) (op : Op) (s : Vectors) :
    execute f (encode op) s = if allowed f op then .ok (effect s op) else .error .unavailable := by
  simp [execute, roundtrip]

example : allowed ⟨true,true,false,true,true,true⟩ (.vex false 0 1 2) = true ∧
          allowed ⟨true,true,false,true,true,true⟩ (.vex true 0 1 2) = false := by decide
end FormLang.Hardware.PackedExecution
