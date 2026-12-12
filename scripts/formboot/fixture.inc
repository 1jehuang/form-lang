# User-side SysV adapter. r12 and a stack word must survive every round trip.
.section .user,"ax"
user_entry:
    sub $16, %rsp
    mov %r12, (%rsp)
    mov 32(%r12), %rdx
    call invoke
    int $0x80
    cmp %r12, (%rsp)
    jne poisoned
.if CASE
    .if CASE == 11
    cmp $B, %r12
    .else
    cmp $A, %r12
    .endif
    jne continue
    .if CASE == 1
    mov 0x100000, %rax
    .elseif CASE == 2
    mov B, %rax
    .elseif CASE == 3
    movq $0, B
    .elseif CASE == 4
    movb $0, 0x200000
    .elseif CASE == 5
    movb $0xc3, (%rsp)
    jmp *%rsp
    .elseif CASE == 6
    out %eax, $0xf4
    .elseif CASE == 7
    xor %esp, %esp
    ud2
    .elseif CASE == 8
    mov 0x203ff8, %rax
    .elseif CASE == 9
    movabs $0x800000000000, %rsp
    int $0x80
    .elseif CASE == 10
    mov dataB, %rax
    .elseif CASE == 11
    mov A, %rax
    .endif
    # A successful forbidden operation must not look like the expected trap.
    int $0x81
.endif
continue:
    mov 40(%r12), %rdx
    call invoke
    int $0x80
    cmp %r12, (%rsp)
    jne poisoned
    mov 48(%r12), %rdx
    call invoke
    int $0x81
poisoned:
    ud2
invoke:
    mov %r12, %rdi
    shr $3, %rdi
    lea 1(%rdi), %rsi
    lea 2(%rdi), %rcx
    lea 3(%rdi), %r8
    jmp form_carve

# Read only kernel-owned aliases, even on faults with a bogus user RSP.
.text
trace:
    mov 32(%rbx), %rax
    call hex
    mov 8+120(%rsp), %rax
    call hex
    mov 8+128(%rsp), %rax
    call hex
    xor %eax, %eax
    cmpq $14, 8+120(%rsp)
    jne 1f
    mov %cr2, %rax
1:  call hex
    mov 8+160(%rsp), %rax
    call hex
    mov 24(%rbx), %rsi
    .rept 4
    lodsq
    call hex
    .endr
    mov $10, %al
    jmp putc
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
