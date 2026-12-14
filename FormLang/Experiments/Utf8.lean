import FormLang.Experiments.Levenshtein
import FormLang.Experiments.Utf8Lookup

namespace FormLang.Utf8
open Lookup

-- The low-address byte is index zero in both lanes of vpshufb.
def table (name : String) (t : BitVec 128) : String :=
  let bytes := (List.range 16).map fun i => toString (fetch t (BitVec.ofNat 4 i)).toNat
  name ++ ": .byte " ++ String.intercalate "," (bytes ++ bytes) ++ "\n"

-- Each 32-byte slice uses its three preceding bytes. Saturating subtract and rounded average
-- put q >= E0 and r >= F0 in the sign bits without unsigned compares.
def step (gf : Bool) (off : Nat) (first := false) : String :=
  (if first then x86! {
    vperm2i128 ymm4, ymm0, ymm0, 8;
    vpalignr ymm1, ymm0, ymm4, 15; vpalignr ymm2, ymm0, ymm4, 14;
    vpalignr ymm3, ymm0, ymm4, 13;
  } else
    s!"vmovdqu ymm0, [rdi+{off}]\nvmovdqu ymm1, [rdi+{off}-1]\nvmovdqu ymm2, [rdi+{off}-2]\nvmovdqu ymm3, [rdi+{off}-3]\n") ++ x86! {
    vpand ymm5, ymm1, ymm8;
  } ++ (if gf then x86! {
    vgf2p8affineqb ymm4, ymm1, ymm7, 0;
    vgf2p8affineqb ymm0, ymm0, ymm7, 0;
  } else x86! {
    vpsrlw ymm4, ymm1, 4; vpsrlw ymm0, ymm0, 4;
    vpand ymm4, ymm4, ymm8; vpand ymm0, ymm0, ymm8;
  }) ++ x86! {
    vpshufb ymm1, ymm10, ymm5; vpshufb ymm4, ymm9, ymm4; vpshufb ymm0, ymm11, ymm0;
    vpsubusb ymm2, ymm2, ymm12; vpavgb ymm3, ymm3, ymm8;
    vpand ymm1, ymm1, ymm4; vpor ymm2, ymm2, ymm3;
    vpand ymm0, ymm0, ymm1; vpand ymm2, ymm2, ymm14;
    vpxor ymm0, ymm0, ymm2; vpor ymm15, ymm15, ymm0;
  }

def asciiLoop (groups : Nat) : String := Id.run do
  let mut s := s!"cmp rsi, {128*groups}\njb peel\n.p2align 5\nascii:\n"
  for i in [:groups*2] do
    s := s ++ s!"vmovdqu ymm{i}, [rdi+{64*i}]\nvpor ymm{i}, ymm{i}, [rdi+{64*i+32}]\n"
  for i in [:groups] do
    s := s ++ s!"vpor ymm{i}, ymm{i}, ymm{i+groups}\n"
  for i in [1:groups] do s := s ++ s!"vpor ymm0, ymm0, ymm{i}\n"
  return s ++ s!"vpmovmskb eax, ymm0\ntest eax,eax\njnz peel\nadd rdi,{128*groups}\nsub rsi,{128*groups}\ncmp rsi,{128*groups}\njae ascii\n"

-- After a non-ASCII island, skip whole ASCII spans only when four prior
-- bytes are ASCII and no errors have accumulated. Never skip a pending lead.
def sparseLoop (gf : Bool) : String := x86! {
    cmp rsi, 192; jb dense;
    vmovdqu ymm0, "[rdi-4]"; vpmovmskb eax, ymm0; test eax, eax; jnz dense;
    vptest ymm15, ymm15; jnz invalid;
  } ++ "sparse:\n" ++ x86! {
    vmovdqu ymm0, "[rdi]"; vpor ymm0, ymm0, "[rdi+32]";
    vmovdqu ymm1, "[rdi+64]"; vpor ymm1, ymm1, "[rdi+96]";
    vmovdqu ymm2, "[rdi+128]"; vpor ymm2, ymm2, "[rdi+160]";
    vpor ymm0, ymm0, ymm1; vpor ymm0, ymm0, ymm2;
    vpmovmskb eax, ymm0; test eax, eax; jnz island;
    «add» rdi, 192; «sub» rsi, 192; cmp rsi, 192; jae sparse; «jmp» dense;
  } ++ "island:\n" ++ String.join ((List.range 6).map fun i => step gf (32*i)) ++ x86! {
    «add» rdi, 192; «sub» rsi, 192; cmp rsi, 192; jb dense;
    test "dword ptr [rdi-4]", 2155905152; jnz island;
    vptest ymm15, ymm15; jnz invalid; «jmp» sparse;
  } ++ "dense:\n"

-- SysV red zone: [rsp-52,rsp-17] for a padded tail. The
-- zero after the input catches unfinished sequences, even at length % 32 = 0.
def kernel (groups unroll : Nat) (gf : Bool) : String :=
  ".intel_syntax noprefix\n.text\n.globl form_utf8\nform_utf8:\n" ++ x86! {
    cmp rsi, 32; jae firstvec;
    -- Both ends are inside the slice, including lengths not divisible by 8.
    cmp rsi, 16; jb small8;
    vmovdqu xmm0, "[rdi]"; vpor xmm0, xmm0, "[rdi+rsi-16]";
    vpmovmskb eax, xmm0; test eax, eax; jz success; «jmp» setup;
  } ++ "small8:\n" ++ x86! {
    cmp rsi, 8; jb small4;
    mov rax, "[rdi]"; «or» rax, "[rdi+rsi-8]";
    mov rcx, "0x8080808080808080"; test rax, rcx; jz success; «jmp» setup;
  } ++ "small4:\n" ++ x86! {
    cmp rsi, 4; jb tiny;
    mov eax, "[rdi]"; «or» eax, "[rdi+rsi-4]";
    test eax, 2155905152; jz success; «jmp» setup;
  } ++ "tiny:\n" ++ x86! {
    test rsi, rsi; jz success;
    test "byte ptr [rdi]", 128; jnz setup;
    inc rdi; dec rsi; «jmp» tiny;
  } ++ "firstvec:\n" ++ x86! {
    vmovdqu ymm0, "[rdi]"; vpmovmskb eax, ymm0; test eax, eax; jnz setup;
    cmp rsi, 64; jae alignascii;
    vmovdqu ymm0, "[rdi+rsi-32]"; vpmovmskb eax, ymm0; test eax, eax; jz success; «jmp» setup;
  } ++ "alignascii:\n" ++ x86! {
    mov eax, edi; «and» eax, 31; «add» rdi, 32; «sub» rdi, rax;
    «sub» rsi, 32; «add» rsi, rax;
  } ++ asciiLoop groups ++ "peel:\n" ++ x86! {
    cmp rsi, 32; jb lastascii;
    vmovdqu ymm0, "[rdi]"; vpmovmskb eax, ymm0; test eax, eax; jnz setup;
    «add» rdi, 32; «sub» rsi, 32; «jmp» peel;
  } ++ "lastascii:\n" ++ x86! {
    -- Preceding bytes have already been checked, but the first alignment
    -- adjustment might only have consumed one byte. Use the short path.
    «jmp» form_utf8;
  } ++
  "setup:\n" ++ x86! {
    test rsi, rsi; jz success;
    vmovdqa ymm9, "[rip+hi]"; vmovdqa ymm10, "[rip+lo]"; vmovdqa ymm11, "[rip+cur]";
    vpbroadcastb ymm8, "byte ptr [rip+nibble]";
    vpbroadcastb ymm12, "byte ptr [rip+sub2]";
    vpbroadcastb ymm14, "byte ptr [rip+signbit]";
  } ++ (if gf then x86! { vpbroadcastq ymm7, "[rip+matrix]"; } else "") ++ x86! {
    vpxor ymm15, ymm15, ymm15;
    cmp rsi, 32; jae firstfull;
    -- Load both ends, then discard the overlap with a shuffle. The 32nd
    -- byte is always zero, so the usual first-block check includes EOF.
    lea rax, "[rip+trim]"; cmp rsi, 16; jb pack8;
    vmovdqu xmm0, "[rdi]"; vmovdqu xmm1, "[rdi+rsi-16]";
    «sub» rax, rsi; vpshufb xmm1, xmm1, "[rax+32]";
    vinserti128 ymm0, ymm0, xmm1, 1; «jmp» packed;
  } ++ "pack8:\n" ++ x86! {
    cmp rsi, 8; jb pack4;
    vmovq xmm0, "[rdi]"; vmovq xmm1, "[rdi+rsi-8]";
    «sub» rax, rsi; vpshufb xmm1, xmm1, "[rax+16]";
    vpunpcklqdq xmm0, xmm0, xmm1; «jmp» packed;
  } ++ "pack4:\n" ++ x86! {
    cmp rsi, 4; jb packfew;
    vmovd xmm0, "[rdi]"; vmovd xmm1, "[rdi+rsi-4]";
    «sub» rax, rsi; vpshufb xmm1, xmm1, "[rax+8]";
    vpunpckldq xmm0, xmm0, xmm1; «jmp» packed;
  } ++ "packfew:\n" ++ x86! {
    -- setup is entered from tiny on a non-ASCII first byte.
    cmp rsi, 2; jb invalid;
    movzx eax, "word ptr [rdi]"; vmovd xmm0, eax; je packed;
    vpinsrb xmm0, xmm0, "byte ptr [rdi+2]", 2; «jmp» packed;
  } ++ "firstfull:\n" ++ x86! { vmovdqu ymm0, "[rdi]"; } ++
  "packed:\n" ++ step gf 0 true ++ x86! {
    cmp rsi, 32; jb verdict;
    «add» rdi, 32; «sub» rsi, 32;
    -- Recheck a suffix of the first block to align the hot loop. Leave
    -- at least four bytes of history for the final partial-block load.
    mov eax, edi; «and» eax, 31; cmp eax, 28; ja aligned;
    «sub» rdi, rax; «add» rsi, rax;
  } ++ "aligned:\n" ++ sparseLoop gf ++
  s!"cmp rsi,{32*unroll}\njb remain\n.p2align 5\nblocks:\n" ++
  String.join ((List.range unroll).map fun i => step gf (32*i)) ++
  s!"vptest ymm15,ymm15\njnz invalid\nadd rdi,{32*unroll}\nsub rsi,{32*unroll}\ncmp rsi,{32*unroll}\njae blocks\nremain:\n" ++
  x86! { cmp rsi, 32; jb finish; } ++ step gf 0 ++ x86! {
    «add» rdi, 32; «sub» rsi, 32; «jmp» remain;
  } ++ "finish:\n" ++ x86! {
    mov eax, "[rdi-4]"; mov "[rsp-52]", eax; vmovdqu "[rsp-48]", ymm15;
    vptest ymm15, ymm15; jnz invalid;
    cmp rsi, 16; jb copy8;
    vmovdqu xmm0, "[rdi]"; vmovdqu xmm1, "[rdi+rsi-16]";
    vmovdqu "[rsp-48]", xmm0; vmovdqu "[rsp+rsi-64]", xmm1; «jmp» padded;
  } ++ "copy8:\n" ++ x86! {
    cmp rsi, 8; jb copyfew;
    mov rax, "[rdi]"; mov rcx, "[rdi+rsi-8]";
    mov "[rsp-48]", rax; mov "[rsp+rsi-56]", rcx; «jmp» padded;
  } ++ "copyfew:\n" ++ x86! {
    mov rcx, rsi; mov rsi, rdi; lea rdi, "[rsp-48]";
  } ++ "rep movsb\npadded:\n" ++ x86! { lea rdi, "[rsp-48]"; } ++ step gf 0 ++ "verdict:\n" ++ x86! {
    vptest ymm15, ymm15; jnz invalid;
  } ++ "success:\n" ++ x86! { mov eax, 1; vzeroupper; «ret»; } ++
  "invalid:\n" ++ x86! { «xor» eax, eax; vzeroupper; «ret»; } ++
  ".section .rodata\n.p2align 5\n" ++ table "hi" prevHi ++ table "lo" prevLo ++ table "cur" currHi ++
  "trim: .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n.fill 16,1,128\nmatrix: .quad 0x1020408000000000\nnibble: .byte 15\nsub2: .byte 96\nsignbit: .byte 128\n.section .note.GNU-stack,\"\",@progbits\n"
end FormLang.Utf8

def main (args : List String) : IO Unit := do
  let g := (args[0]?.bind String.toNat?).getD 3
  let u := (args[1]?.bind String.toNat?).getD 4
  if g < 1 || g > 8 || u < 1 || u > 16 then throw (IO.userError "invalid unrolling")
  IO.print (FormLang.Utf8.kernel g u (args.contains "gfni"))
