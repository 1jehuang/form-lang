.intel_syntax noprefix
.text
.globl triple_separate, triple_fused
.type triple_separate,@function
triple_separate:
    lea rax, [rdi+rdi]
    add rax, rdi
    ret
.size triple_separate, .-triple_separate
.type triple_fused,@function
triple_fused:
    lea rax, [rdi+rdi*2]
    ret
.size triple_fused, .-triple_fused
.section .note.GNU-stack,"",@progbits
