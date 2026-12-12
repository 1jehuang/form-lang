hex:
    mov %rax, %rdi
    mov $16, %ecx
1:  rol $4, %rdi
    mov %edi, %eax
    and $15, %al
    cmp $10, %al
    jb 2f
    add $39, %al
2:  add $48, %al
    call putc
    loop 1b
    mov $32, %al
putc:
    mov %al, %ah
    mov $0x3fd, %dx
1:  in %dx, %al
    test $0x20, %al
    jz 1b
    mov %ah, %al
    mov $0x3f8, %dx
    out %al, %dx
    ret

done:
    mov $done_msg, %esi
    mov $0x10, %ebx
    jmp finish
failed:
    mov $fail_msg, %esi
    mov $0x11, %ebx
finish:
    lodsb
    test %al, %al
    jz 1f
    call putc
    jmp finish
1:  mov %ebx, %eax
    out %eax, $0xf4
    hlt
.section .rodata
done_msg: .asciz "FORM BOOT DONE\n"
fail_msg: .asciz "FORM BOOT FAIL\n"
