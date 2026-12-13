import FormLang.Asm
import FormLang.Sys.Core
import FormLang.Backend.X64

namespace FormLang.Levenshtein
open Isa Sys

/- System V args: row and pattern addresses in 8-byte slots, column count,
   text byte, new row number, old row number. Update one DP row in place.
   Nat subtraction saturates: x - (x - y) = min x y. -/
def sysRow : Sys Unit := do
  let row := arg 0
  let pat := arg 1
  let n := arg 2
  let ch := arg 3
  let left := arg 4
  let diag := arg 5
  let one ← imm 1
  let zero ← imm 0
  whileNz n do
    setAdd row row one
    let above ← load row
    let c ← load pat
    let tmp ← Sys.sub c ch
    let rev ← Sys.sub ch c
    setAdd tmp tmp rev
    ifZero tmp (pure ()) (setAdd diag diag one)
    setSub tmp left above
    setSub left left tmp
    setAdd left left one
    setSub tmp left diag
    setSub left left tmp
    store row left
    setAdd diag above zero
    setAdd pat pat one
    setSub n n one

def asmRow := asm! {
  li 16, 1; li 17, 0;
  bz 2, 20;
  add 0, 0, 16; ld 18, 0; ld 19, 1;
  sub 20, 19, 3; sub 21, 3, 19; add 20, 20, 21;
  bz 20, 3; add 5, 5, 16; jmp 1;
  sub 20, 4, 18; sub 4, 4, 20; add 4, 4, 16;
  sub 20, 4, 5; sub 4, 4, 20; st 0, 4;
  add 5, 18, 17; add 1, 1, 16; sub 2, 2, 16; jmp (-19);
}

theorem same_code : compile (gen sysRow) = asmRow := by rfl

end FormLang.Levenshtein

namespace FormLang.Levenshtein

/-- Experimental Intel syntax. Register names and immediates pass through;
    quote memory operands. GNU as checks operand combinations, not Lean. -/
declare_syntax_cat xOperand
syntax ident : xOperand
syntax num : xOperand
syntax str : xOperand
macro "x86!" "{" lines:(ident (xOperand),* ";")* "}" : term => do
  let mut out := ""
  for line in lines do
    let name := line.raw[0].getId.toString
    let ops ← line.raw[1].getSepArgs.mapM fun op => do
      if let some s := op[0].isStrLit? then return s
      if let some n := op[0].isNatLit? then return toString n
      return op[0].getId.toString
    out := out ++ name ++ " " ++ String.intercalate ", " ops.toList ++ "\n"
  return Lean.quote out

/- Four independent Myers bit vectors. Each call sweeps one 64-bit pattern
   block over the text. rdi = text, rsi = end, rdx = 256 x 4 equality masks,
   rcx = horizontal carry pairs per text byte, r8 = final Pv/Mv vectors.
   First block injects (+1,0). Other blocks consume the preceding block's
   outgoing top bits. Final vertical differences sum to distance - text length. -/
def sweep (first last : Bool) :=
  let name := "lev_" ++ (if first then "first" else "next") ++ (if last then "_last" else "")
  s!".p2align 5\n.globl {name}\n{name}:\n" ++ x86! {
    vpcmpeqd ymm15, ymm15, ymm15;
    vmovdqa ymm0, ymm15;
    vpxor ymm1, ymm1, ymm1;
    vpsrlq ymm14, ymm15, 63;
    cmp rdi, rsi;
    je finished;
  } ++ "loopbyte:\n" ++ x86! {
    movzx eax, "byte ptr [rdi]";
    shl eax, 5;
    vmovdqu ymm2, "[rdx+rax]";
    vpor ymm3, ymm2, ymm1;
  } ++ (if first then "" else x86! {
    vmovdqu ymm14, "[rcx]";
    vmovdqu ymm13, "[rcx+32]";
    vpor ymm2, ymm2, ymm13;
  }) ++ x86! {
    vpand ymm4, ymm2, ymm0;
    vpaddq ymm4, ymm4, ymm0;
    vpxor ymm4, ymm4, ymm0;
    vpor ymm4, ymm4, ymm2;
    vpand ymm5, ymm0, ymm4;
    vpor ymm6, ymm0, ymm4;
    vpxor ymm6, ymm6, ymm15;
    vpor ymm6, ymm6, ymm1;
  } ++ (if last then "" else x86! {
    vpsrlq ymm7, ymm6, 63;
    vpsrlq ymm8, ymm5, 63;
    vmovdqu "[rcx]", ymm7;
    vmovdqu "[rcx+32]", ymm8;
  }) ++ x86! {
    vpaddq ymm6, ymm6, ymm6;
    vpaddq ymm5, ymm5, ymm5;
    vpor ymm6, ymm6, ymm14;
  } ++ (if first then "" else x86! { vpor ymm5, ymm5, ymm13; }) ++ x86! {
    vpand ymm1, ymm3, ymm6;
    vpor ymm0, ymm3, ymm6;
    vpxor ymm0, ymm0, ymm15;
    vpor ymm0, ymm0, ymm5;
    lea rcx, "[rcx+64]";
    inc rdi;
    cmp rdi, rsi;
    jne loopbyte;
  } ++ "finished:\n" ++ x86! {
    vmovdqu "[r8]", ymm0;
    vmovdqu "[r8+32]", ymm1;
    vzeroupper;
    ret;
  } |>.replace "loopbyte" (name ++ "_loop") |>.replace "finished" (name ++ "_done")

open Backend.X64 Isa

def emitFiles (dir : System.FilePath) : IO Unit := do
  for (name, code) in [("sys_row", compile (Sys.gen sysRow)), ("asm_row", asmRow)] do
    match object name code with
    | .ok bytes => IO.FS.writeBinFile (dir / (name ++ ".o")) bytes
    | .error msg => throw (IO.userError msg)
  IO.FS.writeFile (dir / "native.s") <| ".intel_syntax noprefix\n.text\n" ++
    sweep true true ++ sweep true false ++ sweep false false ++ sweep false true

end FormLang.Levenshtein
