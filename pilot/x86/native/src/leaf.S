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
