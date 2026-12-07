import FormLang.Hardware.Xps388H

/-! Exact whole-instruction recognition for three register forms only. Intel
SDM order 325383, Vol. 2 PADDQ/VPADDQ and Vol. 1 §14.3 (AVX state detection).
Baseline: 64-bit user code, enabled legacy SSE state, no pending fault or trap.
Feature predicates are environment inputs, not inferred from instruction bytes. -/
namespace FormLang.Hardware.PackedDecode
open Xps388H

inductive Op | addXmm0Xmm1 | addYmm0Ymm1Ymm2 | addXmm0Xmm1Xmm2 deriving DecidableEq, Repr

def bytes : Op → List UInt8
  | .addXmm0Xmm1 => [0x66,0x0f,0xd4,0xc1]
  | .addYmm0Ymm1Ymm2 => [0xc5,0xf5,0xd4,0xc2]

  | .addXmm0Xmm1Xmm2 => [0xc5,0xf1,0xd4,0xc2]

def decode (bs : List UInt8) : Option Op :=
  if bs = bytes .addXmm0Xmm1 then some .addXmm0Xmm1 else
  if bs = bytes .addYmm0Ymm1Ymm2 then some .addYmm0Ymm1Ymm2 else
  if bs = bytes .addXmm0Xmm1Xmm2 then some .addXmm0Xmm1Xmm2 else none

theorem decode_exact (bs : List UInt8) (op : Op) : decode bs = some op ↔ bs = bytes op := by
  by_cases a : bs = bytes .addXmm0Xmm1 <;> by_cases b : bs = bytes .addYmm0Ymm1Ymm2 <;> by_cases c : bs = bytes .addXmm0Xmm1Xmm2 <;> cases op <;> simp_all [decode, bytes]

structure Features where
  sse2 : Bool
  avx : Bool
  avx2 : Bool
  osxsave : Bool
  xmmState : Bool
  ymmState : Bool
  deriving Repr

def enabled (f : Features) : Op → Bool
  | .addXmm0Xmm1 => f.sse2
  | .addYmm0Ymm1Ymm2 => f.avx && f.avx2 && f.osxsave && f.xmmState && f.ymmState

  | .addXmm0Xmm1Xmm2 => f.avx && f.osxsave && f.xmmState && f.ymmState

inductive Admission | unsupported | unavailable | ready (op : Op) deriving DecidableEq, Repr

def admit (f : Features) (bs : List UInt8) : Admission :=
  match decode bs with
  | none => .unsupported
  | some op => if enabled f op then .ready op else .unavailable

example : admit ⟨true,true,true,true,true,false⟩ (bytes .addYmm0Ymm1Ymm2) = .unavailable := by decide
example : admit ⟨true,true,true,true,true,true⟩ [0x90] = .unsupported := by decide

example : admit ⟨true,true,false,true,true,true⟩ (bytes .addXmm0Xmm1Xmm2) = .ready .addXmm0Xmm1Xmm2 := by decide
example : admit ⟨true,true,false,true,true,false⟩ (bytes .addXmm0Xmm1Xmm2) = .unavailable := by decide

end FormLang.Hardware.PackedDecode
