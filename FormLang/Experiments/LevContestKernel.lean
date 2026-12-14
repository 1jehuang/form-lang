import FormLang.Experiments.Levenshtein

namespace FormLang.LevContest

/-- Specialize away all carry traffic for one-block requests. Between blocks,
   each text position stores the two one-bit horizontal differences as bytes.
   r8/r9 = Pv/Mv, r10 = Xv, r11 = Xh, rax/rdx = Ph/Mh. -/
def column (first last : Bool) : String :=
  x86! {
    movzx eax, "byte ptr [r14+rsi]";
    mov rax, "[rbx+rax*8]";
    mov r10, rax; «or» r10, r9;
  } ++ (if first then "" else x86! {
    movzx ecx, "byte ptr [carry+rsi*2+1]";
    «or» rax, rcx;
  }) ++ x86! {
    mov r11, rax; «and» r11, r8; «add» r11, r8; «xor» r11, r8; «or» r11, rax;
    mov rdx, r11; «and» rdx, r8;
    mov rax, r11; «or» rax, r8; «not» rax; «or» rax, r9;
  } ++ (if first then "" else x86! { movzx edi, "byte ptr [carry+rsi*2]"; }) ++
  (if last then "" else x86! {
    mov r8, rax; shr r8, 63; mov "[carry+rsi*2]", r8b;
    mov r9, rdx; shr r9, 63; mov "[carry+rsi*2+1]", r9b;
  }) ++ (if first then x86! {
    lea rax, "[rax+rax+1]"; «add» rdx, rdx;
  } else x86! {
    lea rax, "[rdi+rax*2]"; lea rdx, "[rcx+rdx*2]";
  }) ++ x86! {
    mov r9, rax; «and» r9, r10;
    «or» rax, r10; «not» rax; mov r8, rax; «or» r8, rdx;
    inc rsi;
  }

private def loopCode (name : String) (first last : Bool) :=
  ".p2align 5\n" ++ name ++ ":\n" ++ column first last ++
  "cmp esi, r15d\njb " ++ name ++ "\njmp scored\n"

/-- System V distance(a,m,b,n). Shorten identical ends, then choose the
    direction with fewer 64-bit block steps. The DP row starts at text length;
    sum the final vertical differences of every block, masking padding. -/
def kernel : String :=
  ".bss\n.balign 64\nprofile: .skip 2048\ncarry: .skip 8192\n.text\n.p2align 5\ndistance:\n" ++
  x86! {
    cmp esi, ecx; jbe ordered; xchg rdi, rdx; xchg esi, ecx;
  } ++ "ordered:\n" ++ x86! {
    test esi, esi; jz emptySide;
  } ++ "trimFront:\n" ++ x86! {
    movzx eax, "byte ptr [rdi]"; cmp al, "[rdx]"; jne trimBack;
    inc rdi; inc rdx; dec ecx; dec esi; jnz trimFront;
  } ++ "emptySide:\n" ++ x86! { mov eax, ecx; ret; } ++ "trimBack:\n" ++ x86! {
    movzx eax, "byte ptr [rdi+rsi-1]"; cmp al, "[rdx+rcx-1]"; jne choose;
    dec ecx; dec esi; jnz trimBack; «jmp» emptySide;
  } ++ "choose:\n" ++ x86! {
    lea eax, "[rsi+63]"; shr eax, 6; imul eax, ecx;
    lea r8d, "[rcx+63]"; shr r8d, 6; imul r8d, esi;
    cmp eax, r8d; jbe beginBlocks; xchg rdi, rdx; xchg esi, ecx;
  } ++ "beginBlocks:\n" ++ x86! {
    «push» rbp; «push» rbx; «push» r12; «push» r13; «push» r14; «push» r15;
    mov r12, rdi; mov r13d, esi; mov r14, rdx; mov r15d, ecx;
    mov ebp, ecx; mov ebx, "offset profile"; «xor» edi, edi;
  } ++ "blockStart:\n" ++ x86! {
    mov r11d, edi; mov rdi, rbx; «xor» eax, eax; mov ecx, 256;
  }
  ++ "rep stosq\n" ++ x86! {
    mov edi, 64; cmp r13d, edi; cmovb edi, r13d;
    «xor» ecx, ecx;
  } ++ "makeProfile:\n" ++ x86! {
    movzx eax, "byte ptr [r12+rcx]"; mov edx, 1; shl rdx, cl;
    «or» "[rbx+rax*8]", rdx; inc ecx; cmp ecx, edi; jb makeProfile;
    mov r8, "-1"; «xor» r9d, r9d; «xor» esi, esi;
    test r11d, r11d; jnz laterBlock;
    cmp r13d, 64; jbe soloLoop; «jmp» headLoop;
  } ++ "laterBlock:\n" ++ x86! { cmp r13d, 64; jbe tailLoop; «jmp» bodyLoop; } ++
  loopCode "soloLoop" true true ++ loopCode "headLoop" true false ++
  loopCode "bodyLoop" false false ++ loopCode "tailLoop" false true ++
  "scored:\n" ++ x86! {
    cmp r13d, 64; jae noMask;
    mov ecx, 64; «sub» ecx, r13d; shl r8, cl; shl r9, cl;
  } ++ "noMask:\n" ++ x86! {
    popcnt r8, r8; popcnt r9, r9; «add» ebp, r8d; «sub» ebp, r9d;
    «add» r12, 64; mov edi, 1; «sub» r13d, 64; ja blockStart;
    mov eax, ebp; «pop» r15; «pop» r14; «pop» r13; «pop» r12; «pop» rbx; «pop» rbp; ret;
  }

end FormLang.LevContest
