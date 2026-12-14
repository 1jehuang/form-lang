import FormLang.Experiments.Levenshtein

namespace FormLang.LevContest

/-- Linux x86-64 v1 batch driver. Link with a SysV `distance(a,n,b,m)`.
    Reserve the largest legal batch in BSS so read-ahead never needs compaction.
    r12 is the parse cursor, r13 the first unread address, r14 the remaining
    pair count, and r15 the next result slot. -/
def driver : String :=
  ".section .rodata\n.Lready: .ascii \"READY\\n\"\n" ++
  ".bss\n.balign 64\n.Lresults: .skip 4*1024\n" ++
  ".Lbatch: .skip 4+1024*(8+2*4096)\n.Llimit:\n" ++
  ".text\n.globl _start\n_start:\n" ++ x86! {
    lea rsi, "[rip+.Lready]"; mov edx, 6; call ".Lwrite";
    lea r12, "[rip+.Lbatch]"; mov r13, r12;
    lea r15, "[rip+.Lresults]";
    lea r8, "[r12+4]"; call ".Lensure";
    mov r14d, "[r12]"; «add» r12, 4;
    cmp r14d, 1024; ja ".Lbad";
    test r14d, r14d; jz ".Lok";
  } ++ ".Lpair:\n" ++ x86! {
    lea r8, "[r12+8]"; call ".Lensure";
    mov r9d, "[r12]"; mov r10d, "[r12+4]";
    cmp r9d, 4096; ja ".Lbad";
    cmp r10d, 4096; ja ".Lbad";
    «add» r8, r9; «add» r8, r10; call ".Lensure";
    lea rdi, "[r12+8]"; mov esi, r9d;
    lea rdx, "[rdi+r9]"; mov ecx, r10d;
    mov r12, r8; call distance;
    mov "[r15]", eax; «add» r15, 4;
    dec r14d; jnz ".Lpair";
    lea rsi, "[rip+.Lresults]";
    mov rdx, r15; «sub» rdx, rsi; call ".Lwrite";
  } ++ ".Lok:\n" ++ x86! {
    xor edi, edi; «jmp» ".Lexit";
  } ++ ".Lbad:\n" ++ x86! {
    mov edi, 1;
  } ++ ".Lexit:\n" ++ x86! {
    mov eax, 60; syscall;
  } ++
  -- Ensure bytes through r8 (exclusive) are present. No final EOF probe.
  ".Lensure:\n" ++ x86! {
    cmp r13, r8; jae ".Ldone";
    xor eax, eax; xor edi, edi; mov rsi, r13;
    lea rdx, "[rip+.Llimit]"; «sub» rdx, r13; syscall;
    cmp rax, "-4"; je ".Lensure";
    test rax, rax; jle ".Lbad";
    «add» r13, rax; «jmp» ".Lensure";
  } ++ ".Lwrite:\n" ++ x86! {
    mov eax, 1; mov edi, 1; syscall;
    cmp rax, "-4"; je ".Lwrite";
    test rax, rax; jle ".Lbad";
    «add» rsi, rax; «sub» rdx, rax; jnz ".Lwrite";
  } ++ ".Ldone:\n" ++ x86! { ret; }

end FormLang.LevContest
