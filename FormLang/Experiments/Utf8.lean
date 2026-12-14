import FormLang.Experiments.Levenshtein

/- Reuse the experimental x86! emitter. System V: (bytes, length) → bool.
   Generate continuation obligations in a 64-bit mask. Bits 32..34 carry
   across blocks. A scalar tail receives any remaining obligations. -/
namespace FormLang.Utf8

def kernel : String := ".intel_syntax noprefix\n.text\n.globl form_utf8\nform_utf8:\n" ++ x86! {
  «xor» edx, edx;
  cmp rsi, 128; jb setup;
} ++ "ascii:\n" ++ x86! {
  vmovdqu ymm0, "[rdi]"; vmovdqu ymm1, "[rdi+64]";
  vpor ymm0, ymm0, "[rdi+32]"; vpor ymm1, ymm1, "[rdi+96]";
  vpor ymm0, ymm0, ymm1; vpmovmskb eax, ymm0; test eax, eax; jnz setup;
  «add» rdi, 128; «sub» rsi, 128; cmp rsi, 128; jae ascii;
} ++ "setup:\n" ++ x86! {
  cmp rsi, 32; jb tail;
  vpbroadcastb ymm4, "byte ptr [rip+c0]";
  vpbroadcastb ymm5, "byte ptr [rip+e0]";
  vpbroadcastb ymm6, "byte ptr [rip+f0]";
  vpbroadcastb ymm7, "byte ptr [rip+f4]";
  vpbroadcastb ymm8, "byte ptr [rip+c2]";
  vpbroadcastb ymm9, "byte ptr [rip+edbyte]";
} ++ ".p2align 5\nblock:\n" ++ x86! {
  vmovdqu ymm0, "[rdi]";
  vpcmpgtb ymm1, ymm4, ymm0;
  vpmovmskb eax, ymm0; vpmovmskb ecx, ymm1;
  vpminub ymm2, ymm0, ymm5; vpcmpeqb ymm2, ymm2, ymm5;
  vpminub ymm3, ymm0, ymm6; vpcmpeqb ymm3, ymm3, ymm6;
  vpmovmskb r8d, ymm2; vpmovmskb r9d, ymm3;
  «xor» eax, ecx;
  shl rax, 1; «or» rdx, rax; shl r8, 2; shl r9, 3;
  «or» rdx, r8; «or» rdx, r9; cmp edx, ecx; jne bad;
  shr rdx, 32;
  vpcmpgtb ymm2, ymm8, ymm0; vpxor ymm2, ymm2, ymm1;
  vpsubusb ymm3, ymm0, ymm7; vpor ymm2, ymm2, ymm3;
  vptest ymm2, ymm2; jnz bad;
  vpcmpeqb ymm1, ymm0, ymm5; vpcmpeqb ymm2, ymm0, ymm9;
  vpcmpeqb ymm3, ymm0, ymm6; vpcmpeqb ymm0, ymm0, ymm7;
  vpor ymm1, ymm1, ymm2; vpor ymm3, ymm3, ymm0; vpor ymm1, ymm1, ymm3;
  vpmovmskb eax, ymm1; test eax, eax; jz nextblock;
} ++ "special:\n" ++ x86! {
  bsf ecx, eax; inc ecx; cmp rcx, rsi; jae bad;
  movzx r8d, "byte ptr [rdi+rcx-1]"; movzx r9d, "byte ptr [rdi+rcx]";
  cmp r8d, 237; je surrogate; cmp r8d, 244; je above;
  cmp r8d, 240; je four; cmp r9d, 160; jb bad; «jmp» checked;
} ++ "four:\n" ++ x86! { cmp r9d, 144; jb bad; «jmp» checked; } ++
  "surrogate:\n" ++ x86! { cmp r9d, 160; jae bad; «jmp» checked; } ++
  "above:\n" ++ x86! { cmp r9d, 144; jae bad; } ++
  "checked:\n" ++ x86! { lea ecx, "[rax-1]"; «and» eax, ecx; jnz special; } ++
  "nextblock:\n" ++ x86! { «add» rdi, 32; «sub» rsi, 32; cmp rsi, 32; jae block; } ++
  "tail:\n" ++ x86! { vzeroupper; «jmp» utf8_tail; } ++
  "bad:\n" ++ x86! { «xor» eax, eax; vzeroupper; «ret»; } ++
  ".section .rodata\nc0: .byte 192\ne0: .byte 224\nf0: .byte 240\nf4: .byte 244\nc2: .byte 194\nedbyte: .byte 237\n.section .note.GNU-stack,\"\",@progbits\n"
end FormLang.Utf8

def main : IO Unit := IO.print FormLang.Utf8.kernel
