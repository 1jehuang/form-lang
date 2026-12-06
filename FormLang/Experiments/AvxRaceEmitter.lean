import FormLang.Core

namespace FormLang.AvxRaceEmitter

/-- A single 32-byte operand of the fixed-size leaf. -/
structure Load where
  chunk : Fin 128

def Load.byteOffset (l : Load) := l.chunk.val * 32

def schedule : List Load := (List.finRange 128).map Load.mk

/-- Execute the straight-line FormLang program to obtain its typed instruction trace. -/
def traceIface : Iface Unit where
  Op := Load
  St := List Load
  step l rev := (l :: rev, 0)

def program : Prog traceIface.Op traceIface.St :=
  schedule.foldr (fun l p => .seq (.op l) p) .skip

def loads := (post traceIface program []).reverse

/- In word units the emitted operands cover precisely [0,512), in order. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exact_coverage : loads.flatMap (fun l =>
    (List.range 4).map (fun i => l.byteOffset / 8 + i)) = List.range 512 := by decide

def Load.asm (l : Load) : String :=
  let r := s!"ymm{l.chunk.val % 8}"
  let m := s!"ymmword ptr [rdi + {l.byteOffset}]"
  if l.chunk.val < 8 then s!"vmovdqu {r}, {m}" else s!"vpaddq {r}, {r}, {m}"

def reduction := ([4, 2, 1] : List Nat).flatMap fun stride =>
  (List.range stride).map fun i => s!"vpaddq ymm{i}, ymm{i}, ymm{i + stride}"

/-- Intel syntax for Rust global_asm!. SysV: RDI must address 512 readable words. -/
def asm := String.intercalate "\n" <|
  [".text", ".p2align 5", ".globl form_fixed_sum", ".type form_fixed_sum, @function",
   "form_fixed_sum:"] ++ loads.map Load.asm ++ reduction ++
  ["vextracti128 xmm1, ymm0, 1", "vpaddq xmm0, xmm0, xmm1", "vpsrldq xmm1, xmm0, 8",
   "vpaddq xmm0, xmm0, xmm1", "vmovq rax, xmm0", "vzeroupper", "ret",
   ".size form_fixed_sum, .-form_fixed_sum"]

end FormLang.AvxRaceEmitter
