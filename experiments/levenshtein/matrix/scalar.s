# Local System V scalar Wagner-Fischer baseline. Same slot-index ABI as sys_row.
.intel_syntax noprefix
.text
.globl scalar_row
.type scalar_row,@function
scalar_row:
    shl rdi, 3
    shl rsi, 3
    xor eax, eax
    test rdx, rdx
    jz .Ldone
.p2align 4
.Lcell:
    mov r10, [rdi+rax*8+8]
    xor r11d, r11d
    cmp [rsi+rax*8], rcx
    setne r11b
    add r9, r11
    cmp r8, r10
    cmova r8, r10
    inc r8
    cmp r8, r9
    cmova r8, r9
    mov [rdi+rax*8+8], r8
    mov r9, r10
    inc rax
    cmp rax, rdx
    jb .Lcell
.Ldone:
    ret
.size scalar_row,.-scalar_row
.section .note.GNU-stack,"",@progbits
