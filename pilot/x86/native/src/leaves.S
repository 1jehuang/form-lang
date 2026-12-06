.text
.globl form_copy
.type form_copy,@function
form_copy:
    mov ecx, {count}
    rep movsb
    ret
.size form_copy, .-form_copy
