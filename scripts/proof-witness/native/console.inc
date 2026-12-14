# Test-only COM1 diagnostics. Never let an unexpected dispatcher exit
# produce success. Do not depend on a C stack when reporting a trap.
.text
pilot_success:
    mov pilot_calls, %rdi
    mov $16, %ecx
1:  rol $4, %rdi
    mov %edi, %eax
    and $15, %al
    cmp $10, %al
    jb 2f
    add $39, %al
2:  add $48, %al
    call pilot_putc
    loop 1b
    mov $done_msg, %esi
    mov $0x10, %ebx
    jmp pilot_finish

done:
failed:
    mov $fail_msg, %esi
    mov $0x11, %ebx
pilot_finish:
    lodsb
    test %al, %al
    jz pilot_exit
    call pilot_putc
    jmp pilot_finish

pilot_putc:
    mov %al, %ah
    mov $0x3fd, %dx
    mov $1000000, %r8d
1:  in %dx, %al
    test $0x20, %al
    jnz 2f
    dec %r8d
    jnz 1b
    mov $0x11, %ebx
    jmp pilot_exit
2:  mov %ah, %al
    mov $0x3f8, %dx
    out %al, %dx
    ret

pilot_exit:
    mov %ebx, %eax
    out %eax, $0xf4
    cli
1:  hlt
    jmp 1b
.section .rodata
done_msg: .asciz " FORM BOOT DONE\n"
fail_msg: .asciz "FORM BOOT FAIL\n"

# Reserve the original paired console's space before GDT/TSS placement.
.data
.skip 112
