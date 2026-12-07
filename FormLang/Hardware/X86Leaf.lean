import FormLang.Hardware.PackedDecode
import FormLang.Hardware.RegisterFile
import FormLang.Hardware.IntegerControl
import FormLang.Hardware.MemoryAccess
import FormLang.Hardware.SysVLeaf

/-! Executable connections between feature/byte admission and vector effects,
and between the ordinary RAM and SysV return-boundary projections. -/
namespace FormLang.Hardware.X86Leaf
open RegisterFile PackedDecode

inductive Refusal | unsupported | unavailable deriving DecidableEq

def executePacked (f : Features) (bs : List UInt8) (s : Vectors) : Except Refusal Vectors :=
  match admit f bs with
  | .unsupported => .error .unsupported
  | .unavailable => .error .unavailable
  | .ready .addXmm0Xmm1 => .ok (paddq s 0 1)
  | .ready .addYmm0Ymm1Ymm2 => .ok (vpaddq256 s 0 1 2)

  | .ready .addXmm0Xmm1Xmm2 => .ok (vpaddq128 s 0 1 2)

theorem avx2_result (f : Features) (s : Vectors) (h : enabled f .addYmm0Ymm1Ymm2 = true) :
    ∃ t, executePacked f [0xc5,0xf5,0xd4,0xc2] s = .ok t ∧
      (∀ i, t 0 i = s 1 i + s 2 i) ∧ ∀ r : Reg, r ≠ 0 → t r = s r := by
  refine ⟨vpaddq256 s 0 1 2, ?_, vpaddq256_lanes s 0 1 2, ?_⟩
  · simp [executePacked, admit, decode, bytes, h]
  · intro r hr; simp [vpaddq256, hr]

/-- Ordinary 64-bit near return, with the result already computed. The environment
must supply canonical executable target, ordinary stack, no CET shadow stack,
no asynchronous event. This reads the slot; it is not a proof of those conditions. -/
def returnValue (e : MemoryAccess.Env) (m : MemoryAccess.Ram) (s : SysVLeaf.State)
    (v : UInt64) : Except MemoryAccess.Error SysVLeaf.State := do
  let dest ← MemoryAccess.load e m (s.reg .rsp).toNat 8
  return SysVLeaf.finish s v (UInt64.ofNat dest)

theorem return_ok (e : MemoryAccess.Env) (m : MemoryAccess.Ram) (s : SysVLeaf.State)
    (v : UInt64) (dest : Nat) (he : SysVLeaf.entry s)
    (hm : MemoryAccess.load e m (s.reg .rsp).toNat 8 = .ok dest) :
    ∃ t, returnValue e m s v = .ok t ∧ SysVLeaf.returned s t (UInt64.ofNat dest) ∧ t.reg .rax = v := by
  exact ⟨_, by unfold returnValue; rw [hm]; rfl, SysVLeaf.finish_ok s v _ he⟩

end FormLang.Hardware.X86Leaf
