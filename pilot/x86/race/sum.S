.intel_syntax noprefix
.text
.p2align 5
.globl form_vector_sum
.type form_vector_sum, @function
form_vector_sum:
    cmp rsi, 512
    jne .Lgeneral
    # 128 unaligned vectors, striped across eight independent chains.
    .irp n,0,1,2,3,4,5,6,7
        vmovdqu ymm\n, [rdi + 32 * \n]
    .endr
    .irp block,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        .irp n,0,1,2,3,4,5,6,7
            vpaddq ymm\n, ymm\n, [rdi + 256 * \block + 32 * \n]
        .endr
    .endr
    vpaddq ymm0, ymm0, ymm4
    vpaddq ymm1, ymm1, ymm5
    vpaddq ymm2, ymm2, ymm6
    vpaddq ymm3, ymm3, ymm7
    xor eax, eax
    jmp .Lreduce4

.Lgeneral:
    xor eax, eax
    vpxor xmm0, xmm0, xmm0
    vpxor xmm1, xmm1, xmm1
    vpxor xmm2, xmm2, xmm2
    vpxor xmm3, xmm3, xmm3
    mov rcx, rsi
    shr rcx, 4
    jz .Ltail
    .p2align 4
.Lchunk:
    .irp n,0,1,2,3
        vpaddq ymm\n, ymm\n, [rdi + 32 * \n]
    .endr
    sub rdi, -128
    dec rcx
    jnz .Lchunk
.Ltail:
    and esi, 15
    jz .Lreduce4
.Lword:
    add rax, [rdi]
    add rdi, 8
    dec esi
    jnz .Lword
.Lreduce4:
    vpaddq ymm0, ymm0, ymm1
    vpaddq ymm2, ymm2, ymm3
    vpaddq ymm0, ymm0, ymm2
    vextracti128 xmm1, ymm0, 1
    vpaddq xmm0, xmm0, xmm1
    vpsrldq xmm1, xmm0, 8
    vpaddq xmm0, xmm0, xmm1
    vmovq rcx, xmm0
    add rax, rcx
    vzeroupper
    ret
.size form_vector_sum, .-form_vector_sum
.section .note.GNU-stack,"",@progbits
