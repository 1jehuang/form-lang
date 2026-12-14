import FormLang.Experiments.Levenshtein
import FormLang.Experiments.Utf8Lookup

namespace FormLang.Utf8
open Lookup

-- The low-address byte is index zero in both lanes of vpshufb.
def table (name : String) (t : BitVec 128) : String :=
  let bytes := (List.range 16).map fun i => toString (fetch t (BitVec.ofNat 4 i)).toNat
  name ++ ": .byte " ++ String.intercalate "," (bytes ++ bytes) ++ "\n"

-- Each 32-byte slice uses its three preceding bytes. Saturating subtract
-- puts q >= E0 and r >= F0 in the sign bits without unsigned compares.
def step (off : Nat) : String :=
  s!"vmovdqu ymm0, [rdi+{off}]\nvmovdqu ymm1, [rdi+{off}-1]\nvmovdqu ymm2, [rdi+{off}-2]\nvmovdqu ymm3, [rdi+{off}-3]\n" ++ x86! {
    vpsrlw ymm4, ymm1, 4; vpsrlw ymm0, ymm0, 4;
    vpand ymm1, ymm1, ymm8; vpand ymm4, ymm4, ymm8; vpand ymm0, ymm0, ymm8;
    vpshufb ymm1, ymm10, ymm1; vpshufb ymm4, ymm9, ymm4; vpshufb ymm0, ymm11, ymm0;
    vpsubusb ymm2, ymm2, ymm12; vpsubusb ymm3, ymm3, ymm13;
    vpand ymm1, ymm1, ymm4; vpor ymm2, ymm2, ymm3;
    vpand ymm0, ymm0, ymm1; vpand ymm2, ymm2, ymm14;
    vpxor ymm0, ymm0, ymm2; vpor ymm15, ymm15, ymm0;
  }

def asciiLoop (groups : Nat) : String := Id.run do
  let mut s := s!"cmp rsi, {128*groups}\njb setup\n.p2align 5\nascii:\n"
  for i in [:groups*2] do
    s := s ++ s!"vmovdqu ymm{i}, [rdi+{64*i}]\nvpor ymm{i}, ymm{i}, [rdi+{64*i+32}]\n"
  for i in [:groups] do
    s := s ++ s!"vpor ymm{i}, ymm{i}, ymm{i+groups}\n"
  for i in [1:groups] do s := s ++ s!"vpor ymm0, ymm0, ymm{i}\n"
  return s ++ s!"vpmovmskb eax, ymm0\ntest eax,eax\njnz peel\nadd rdi,{128*groups}\nsub rsi,{128*groups}\ncmp rsi,{128*groups}\njae ascii\n"

-- After a non-ASCII island, skip whole ASCII spans only when four prior
-- bytes are ASCII and no errors have accumulated. Never skip a pending lead.
def sparseLoop : String := x86! {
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
  } ++ "island:\n" ++ String.join ((List.range 6).map fun i => step (32*i)) ++ x86! {
    «add» rdi, 192; «sub» rsi, 192; cmp rsi, 192; jb dense;
    test "dword ptr [rdi-4]", 2155905152; jnz island;
    vptest ymm15, ymm15; jnz invalid; «jmp» sparse;
  } ++ "dense:\n"

-- SysV red zone: [rsp-80,rsp-17] for padded first/last blocks. The
-- zero after the input catches unfinished sequences, even at length % 32 = 0.
def kernel (groups unroll : Nat) : String :=
  ".intel_syntax noprefix\n.text\n.globl form_utf8\nform_utf8:\n" ++ x86! {
    cmp rsi, 32; jb setup;
    vmovdqu ymm0, "[rdi]"; vpmovmskb eax, ymm0; test eax, eax; jnz setup;
    mov eax, edi; «and» eax, 31; «add» rdi, 32; «sub» rdi, rax;
    «sub» rsi, 32; «add» rsi, rax;
  } ++ asciiLoop groups ++ "jmp setup\npeel:\n" ++ x86! {
    cmp rsi, 32; jb setup;
    vmovdqu ymm0, "[rdi]"; vpmovmskb eax, ymm0; test eax, eax; jnz setup;
    «add» rdi, 32; «sub» rsi, 32; «jmp» peel;
  } ++
  "setup:\n" ++ x86! {
    test rsi, rsi; jz success;
    vmovdqa ymm9, "[rip+hi]"; vmovdqa ymm10, "[rip+lo]"; vmovdqa ymm11, "[rip+cur]";
    vpbroadcastb ymm8, "byte ptr [rip+nibble]";
    vpbroadcastb ymm12, "byte ptr [rip+sub2]"; vpbroadcastb ymm13, "byte ptr [rip+sub3]";
    vpbroadcastb ymm14, "byte ptr [rip+signbit]";
    vpxor ymm15, ymm15, ymm15;
    vmovdqu "[rsp-80]", ymm15; vmovdqu "[rsp-48]", ymm15;
    cmp rsi, 32; jb shortinput;
    vmovdqu ymm0, "[rdi]"; vmovdqu "[rsp-48]", ymm0;
    lea r8, "[rdi+32]"; lea rdi, "[rsp-48]";
  } ++ step 0 ++ x86! {
    mov rdi, r8; «sub» rsi, 32;
    -- Recheck a suffix of the first block to align the hot loop. Leave
    -- at least four bytes of history for the final partial-block load.
    mov eax, edi; «and» eax, 31; cmp eax, 28; ja aligned;
    «sub» rdi, rax; «add» rsi, rax;
  } ++ "aligned:\n" ++ sparseLoop ++
  s!"cmp rsi,{32*unroll}\njb remain\n.p2align 5\nblocks:\n" ++
  String.join ((List.range unroll).map fun i => step (32*i)) ++
  s!"add rdi,{32*unroll}\nsub rsi,{32*unroll}\ncmp rsi,{32*unroll}\njae blocks\nremain:\n" ++
  x86! { cmp rsi, 32; jb finish; } ++ step 0 ++ x86! {
    «add» rdi, 32; «sub» rsi, 32; «jmp» remain;
  } ++ "finish:\n" ++ x86! {
    mov eax, "[rdi-4]"; mov "[rsp-52]", eax; vmovdqu "[rsp-48]", ymm15;
    vptest ymm15, ymm15; jnz invalid;
  } ++ "shortinput:\n" ++ x86! {
    mov rcx, rsi; mov rsi, rdi; lea rdi, "[rsp-48]";
  } ++ "rep movsb\n" ++ x86! { lea rdi, "[rsp-48]"; } ++ step 0 ++ x86! {
    vptest ymm15, ymm15; jnz invalid;
  } ++ "success:\n" ++ x86! { mov eax, 1; vzeroupper; «ret»; } ++
  "invalid:\n" ++ x86! { «xor» eax, eax; vzeroupper; «ret»; } ++
  ".section .rodata\n.p2align 5\n" ++ table "hi" prevHi ++ table "lo" prevLo ++ table "cur" currHi ++
  "nibble: .byte 15\nsub2: .byte 96\nsub3: .byte 112\nsignbit: .byte 128\n.section .note.GNU-stack,\"\",@progbits\n"
end FormLang.Utf8

def main (args : List String) : IO Unit := do
  let g := (args[0]?.bind String.toNat?).getD 3
  let u := (args[1]?.bind String.toNat?).getD 4
  if g < 1 || g > 8 || u < 1 || u > 16 then throw (IO.userError "invalid unrolling")
  IO.print (FormLang.Utf8.kernel g u)
