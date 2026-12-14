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
    xor %ebx, %ebx
    jmp pilot_wipe
    .fill 3,1,0x90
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
    jmp pilot_wipe
    .fill 3,1,0x90

# Terminal only. Never touch a possibly damaged incoming stack. Keep the
# two sets of paging structures intact. Wipe before the failure receipt,
# then again at exit to include the diagnostic's own CALL return slots.
.section .cleanup,"ax"
pilot_wipe:
    cli
    cld
    xor %eax, %eax
    mov $dataA, %edi
    mov $(6*4096/8), %ecx
    rep stosq
    mov $dataB, %edi
    mov $(0xb600/8), %ecx
    rep stosq
    mov $dataA, %edi
    mov $(6*4096/8), %ecx
    repe scasq
    jne wipe_failed
    mov $dataB, %edi
    mov $(0xb600/8), %ecx
    repe scasq
    jne wipe_failed
    test %ebx, %ebx
    jnz wipe_exit
    mov $pilot_top, %esp
    mov $fail_msg, %esi
    mov $0x11, %ebx
    jmp pilot_finish
wipe_failed:
    mov $0x12, %ebx
wipe_exit:
    # Only status and a fixed supervisor stack pointer survive in GPRs.
    mov %rbx, %rax
    movabs $pilot_top, %rsp
    .irp r,ecx,edx,ebx,ebp,esi,edi,r8d,r9d,r10d,r11d,r12d,r13d,r14d,r15d
    xor %\r, %\r
    .endr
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
