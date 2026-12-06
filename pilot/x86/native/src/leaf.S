.text
.globl form_find
.type form_find,@function
form_find:
    xor eax, eax
3:  cmp rax, rsi
    je 4f
    cmp [rdi+rax], dl
    je 4f
    inc rax
    jmp 3b
4:  ret
.size form_find, .-form_find

# SysV SSE2: consume only complete pairs with unaligned vector loads.
.globl form_sum_pair
.type form_sum_pair,@function
form_sum_pair:
    pxor xmm0, xmm0
    mov rcx, rsi
    shr rcx, 1
    jz 2f
1:  movdqu xmm1, [rdi]
    paddq xmm0, xmm1
    add rdi, 16
    dec rcx
    jnz 1b
2:  movhlps xmm1, xmm0
    paddq xmm0, xmm1
    movq rax, xmm0
    test sil, 1
    jz 3f
    add rax, [rdi]
3:  ret
.size form_sum_pair, .-form_sum_pair
