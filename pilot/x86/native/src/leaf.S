.text
.globl form_copy
.type form_copy,@function
form_copy:
    mov ecx, {count}
    rep movsb
    ret
.size form_copy, .-form_copy
.globl form_sum
.type form_sum,@function
form_sum:
    xor eax, eax
    test rsi, rsi
    jz 2f
1:  add rax, [rdi]
    add rdi, 8
    dec rsi
    jnz 1b
2:  ret
.size form_sum, .-form_sum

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
