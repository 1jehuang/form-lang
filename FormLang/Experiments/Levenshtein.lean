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
   First block injects +1 as (not PH,MH) = (0,0). Other blocks consume the preceding block's
   outgoing top bits. Final vertical differences sum to distance - text length.
   YMM6 stores complemented PH, including the cross-block carry. See
   MyersEncoding.packed and MyersEncoding.transition for the identities.
   Final blocks use sum parity for the shifted MH mask (MyersCascade).
   Earlier blocks also need the unshifted high bit for the next block. -/
def stepBlock (first last second : Bool) :=
  let loadByte := if second then x86! { movzx eax, "byte ptr [r9]"; inc r9; }
                  else x86! { movzx eax, "byte ptr [rdi]"; inc rdi; }
  let body := x86! {
    shl eax, 5;
    vmovdqu ymm2, "[rdx+rax]";
    vpor ymm3, ymm2, negative;
  } ++ (if first then "" else x86! {
    vmovdqu ymm14, "[rcx]";
    vmovdqu ymm13, "[rcx+32]";
    vpor ymm2, ymm2, ymm13;
  }) ++ x86! {
    vpand ymm5, ymm2, positive;
    vpor ymm6, positive, ymm2;
    vpaddq ymm4, ymm5, positive;
  } ++ (if last then x86! {
    vpandn ymm5, ymm2, positive;
    vpor ymm6, ymm6, ymm4;
    vpxor ymm5, ymm5, ymm4;
    vpandn ymm6, negative, ymm6;
    vpaddq ymm6, ymm6, ymm6;
  } else x86! {
    vpor ymm6, ymm6, ymm4;
    vpandn ymm4, ymm4, positive;
    vpandn ymm6, negative, ymm6;
    vpor ymm5, ymm5, ymm4;
    vpsrlq ymm7, ymm6, 63;
    vpsrlq ymm8, ymm5, 63;
    vmovdqu "[rcx]", ymm7;
    vmovdqu "[rcx+32]", ymm8;
    vpaddq ymm6, ymm6, ymm6;
    vpaddq ymm5, ymm5, ymm5;
  }) ++ (if first then "" else x86! {
    vpor ymm6, ymm6, ymm14; vpor ymm5, ymm5, ymm13;
  }) ++ x86! {
    vpandn negative, ymm6, ymm3;
    vpandn positive, ymm5, ymm3;
    vpandn positive, positive, ymm6;
  }
  let advance := if first && last then "" else x86! { lea rcx, "[rcx+64]"; }
  loadByte ++ (body.replace "positive" (if second then "ymm9" else "ymm0")
                   |>.replace "negative" (if second then "ymm10" else "ymm1")) ++ advance

/-- Equal-length texts can share a loop with separate dependency chains.
    r9 supplies text two. Carry pairs are interleaved in byte order. -/
def sweep (paired first last : Bool) :=
  let name := (if paired then "pair_" else "lev_") ++
    (if first then "first" else "next") ++ (if last then "_last" else "")
  s!".p2align 5\n.globl {name}\n{name}:\n" ++ x86! {
    vpcmpeqd ymm15, ymm15, ymm15;
    vmovdqa ymm0, ymm15;
    vpxor ymm1, ymm1, ymm1;
    vpsrlq ymm14, ymm15, 63;
  } ++ (if paired then x86! { vmovdqa ymm9, ymm0; vmovdqa ymm10, ymm1; } else "") ++
  x86! { cmp rdi, rsi; je finished; } ++ "loopbyte:\n" ++
  stepBlock first last false ++ (if paired then stepBlock first last true else "") ++
  x86! { cmp rdi, rsi; jne loopbyte; } ++ "finished:\n" ++ x86! {
    vmovdqu "[r8]", ymm0;
    vmovdqu "[r8+32]", ymm1;
  } ++ (if paired then x86! {
    vmovdqu "[r8+64]", ymm9;
    vmovdqu "[r8+96]", ymm10;
  } else "") ++ x86! { vzeroupper; ret; }
  |>.replace "loopbyte" (name ++ "_loop") |>.replace "finished" (name ++ "_done")

/-- Single-block specialization only: the initial horizontal +1 and all
    additions must use the new lane width. No inter-block carries here. -/
def narrow (code : String) (bits : Nat) :=
  let suffix := if bits == 16 then "w" else "d"
  code.replace "first_last" s!"short{bits}" |>.replace "vpaddq" ("vpadd" ++ suffix)
    |>.replace "vpsrlq ymm14, ymm15, 63" s!"vpsrl{suffix} ymm14, ymm15, {bits-1}"

/-- Specialize a rendered paired loop for three or four equal-length texts. The third
    pointer is SysV argument seven. YMM11/12 hold its independent Pv/Mv state.
    Each byte still advances the shared carry cursor once per stream. -/
def expandStreams (streams : Nat) (paired : String) : String := Id.run do
  if streams < 3 then return paired
  -- Once Xh and Eq are consumed, reuse their dead registers for outgoing
  -- carries. This frees YMM7/8 for the fourth stream across loop iterations.
  let quad := streams == 4
  let paired := if quad then paired.replace "ymm7" "ymm2" |>.replace "ymm8" "ymm4" else paired
  let marker := "movzx eax, byte ptr [r9]"
  let stop := "cmp rdi, rsi"
  let [before, rest] := paired.splitOn marker | return panic! "expected one second stream"
  let [second, after] := rest.splitOn stop | return panic! "expected one loop back edge"
  let third := (marker ++ second).replace "r9" "r10" |>.replace "ymm9" "ymm11"
    |>.replace "ymm10" "ymm12"
  let init := x86! { mov r10, "[rsp+8]"; vmovdqa ymm11, ymm0; vmovdqa ymm12, ymm1; }
  let finish := x86! { vmovdqu "[r8+128]", ymm11; vmovdqu "[r8+160]", ymm12; }
  let fourth := if quad then
      (marker ++ second).replace "r9" "r11" |>.replace "ymm9" "ymm7" |>.replace "ymm10" "ymm8"
    else ""
  let init := if quad then init ++ x86! {
      mov r11, "[rsp+16]"; vmovdqa ymm7, ymm0; vmovdqa ymm8, ymm1;
    } else init
  let finish := if quad then finish ++ x86! {
      vmovdqu "[r8+192]", ymm7; vmovdqu "[r8+224]", ymm8;
    } else finish
  let [entry, loop] := before.splitOn stop | return panic! "expected one loop entry"
  let [stores, exit] := after.splitOn "vzeroupper" | return panic! "expected one epilogue"
  return (entry ++ init ++ stop ++ loop ++ marker ++ second ++ third ++ fourth ++ stop ++ stores ++
   finish ++ "vzeroupper" ++ exit).replace "pair_" (if quad then "quad_" else "triple_")

open Backend.X64 Isa

def emitFiles (dir : System.FilePath) : IO Unit := do
  for (name, code) in [("sys_row", compile (Sys.gen sysRow)), ("asm_row", asmRow)] do
    match object name code with
    | .ok bytes => IO.FS.writeBinFile (dir / (name ++ ".o")) bytes
    | .error msg => throw (IO.userError msg)
  IO.FS.writeFile (dir / "native.s") <| ".intel_syntax noprefix\n.text\n" ++
    String.join ([1, 2, 3, 4].map fun streams =>
      let p := streams > 1
      let loops := [sweep p true true, sweep p true false, sweep p false false, sweep p false true,
                    narrow (sweep p true true) 32, narrow (sweep p true true) 16]
      String.join (loops.map (expandStreams streams)))

end FormLang.Levenshtein
