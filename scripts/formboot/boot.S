# QEMU Multiboot v1 entry, flat protected mode with paging off.
.section .multiboot,"a"
.long 0x1badb002, 0, -0x1badb002

.text
.code32
.globl _start
_start:
    cli
    cld
    lgdt gdtr
    mov %cr4, %eax
    or $0x20, %eax                 # PAE
    mov %eax, %cr4
    mov $pml4, %eax
    mov %eax, %cr3
    mov $0xc0000080, %ecx          # EFER.LME
    rdmsr
    or $0x100, %eax
    wrmsr
    mov %cr0, %eax
    or $0x80000000, %eax           # paging
    mov %eax, %cr0
    ljmp $8, $long_mode

.code64
long_mode:
    mov $16, %ax
    mov %ax, %ds
    mov %ax, %es
    mov %ax, %ss
    mov $stack_top, %esp

    # COM1: divisor 1, 8N1, polled transmit.
    mov $0x3fb, %dx
    mov $0x80, %al
    out %al, %dx
    mov $0x3f8, %dx
    mov $1, %al
    out %al, %dx
    inc %dx
    xor %eax, %eax
    out %al, %dx
    mov $0x3fb, %dx
    mov $3, %al
    out %al, %dx

    # Fixed test vectors only. The object owns all four state writes.
    mov $24, %edx
    call invoke
    cmpq $1, flag
    jne failed
    cmpq $arena, output
    jne failed
    cmpq $arena+24, cursor
    jne failed
    cmpq $40, remaining
    jne failed
    mov $fit_msg, %esi
    call puts

    # One byte too large. Keep the previous output and nonzero flag as probes.
    mov $41, %edx
    call invoke
    cmpq $0, flag
    jne failed
    cmpq $arena, output
    jne failed
    cmpq $arena+24, cursor
    jne failed
    cmpq $40, remaining
    jne failed
    mov $reject_msg, %esi
    call puts

    # Exact fit from the updated cursor.
    mov $40, %edx
    call invoke
    cmpq $1, flag
    jne failed
    cmpq $arena+24, output
    jne failed
    cmpq $arena+64, cursor
    jne failed
    cmpq $0, remaining
    jne failed
    mov $pass_msg, %esi
    call puts
    mov $0x10, %eax
    jmp exit
failed:
    mov $fail_msg, %esi
    call puts
    mov $0x11, %eax
exit:
    out %eax, $0xf4
    hlt

# SysV tail call: state pointers in words, request in bytes (rdx).
invoke:
    mov $cursor, %edi
    shr $3, %rdi
    mov $remaining, %esi
    shr $3, %rsi
    mov $output, %ecx
    shr $3, %rcx
    mov $flag, %r8d
    shr $3, %r8
    jmp form_carve

puts:
    mov $0x3fd, %dx
1:  in %dx, %al
    test $0x20, %al
    jz 1b
    lodsb
    test %al, %al
    jz 2f
    mov $0x3f8, %dx
    out %al, %dx
    jmp puts
2:  ret

.section .rodata
fit_msg:    .asciz "form_carve fit OK\n"
reject_msg: .asciz "form_carve rejection OK\n"
pass_msg:   .asciz "form_carve exact fit OK\nFORM BOOT PASS\n"
fail_msg:   .asciz "FORM BOOT FAIL\n"

.data
.balign 4096
pml4: .quad pdpt + 3
.balign 4096
pdpt: .quad pd + 3
.balign 4096
pd:   .quad 0x83                   # identity map first 2 MiB
.zero 4096 - 8
gdt:
    .quad 0, 0x00af9a000000ffff, 0x00cf92000000ffff
gdtr:
    .word gdtr - gdt - 1
    .long gdt
.balign 8
cursor:    .quad arena
remaining: .quad 64
output:    .quad -1
flag:      .quad 0

.bss
.balign 16
arena: .skip 64
.skip 16384
stack_top:
.section .note.GNU-stack,"",@progbits
