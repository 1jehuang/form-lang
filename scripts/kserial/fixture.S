# Standalone Multiboot v1 ELF32. Identity map the first 2 MiB and enter
# long mode. No disk, interrupts, firmware calls or host device access.
.section .text
.code32
.long 0x1badb002, 0, -0x1badb002
.global _start
_start:
    cli
    cld
    mov $tables, %edi
    xor %eax, %eax
    mov $3072, %ecx
    rep stosl
    movl $tables+4099, tables
    movl $tables+8195, tables+4096
    movl $0x83, tables+8192
    mov %cr4, %eax
    or $32, %eax
    mov %eax, %cr4
    mov $tables, %eax
    mov %eax, %cr3
    mov $0xc0000080, %ecx
    rdmsr
    or $0x100, %eax
    wrmsr
    lgdt descriptor
    mov %cr0, %eax
    or $0x80000000, %eax
    mov %eax, %cr0
    ljmp $8, $long_mode
.align 8
gdt:
    .quad 0, 0x00af9a000000ffff, 0x00cf92000000ffff
descriptor:
    .word 23
    .long gdt
.code64
long_mode:
    mov $16, %eax
    mov %ax, %ds
    mov %ax, %es
    mov %ax, %ss
    mov $stack_top, %esp
    # COM1: disable interrupts, divisor 1, 8N1, DLAB clear, FIFO off.
    mov $0x3fb, %edx
    mov $3, %al
    out %al, %dx
    mov $0x3f9, %edx
    xor %eax, %eax
    out %al, %dx
    mov $0x3fb, %edx
    mov $0x80, %al
    out %al, %dx
    mov $0x3f8, %edx
    mov $1, %al
    out %al, %dx
    inc %edx
    xor %eax, %eax
    out %al, %dx
    mov $0x3fb, %edx
    mov $3, %al
    out %al, %dx

    # A timeout must return zero without writing even on an idle UART.
    mov $0x58, %edi
    xor %esi, %esi
    call tx
    test %rax, %rax
    jnz fail
    xor %ebx, %ebx
again:
    mov %ebx, %edi
    mov $65536, %esi
    call tx
    cmp $1, %rax
    jne fail
    inc %ebx
    cmp $256, %ebx
    jne again
    mov $16, %al
    jmp exit
fail:
    mov $17, %al
exit:
    out %al, $0xf4
    hlt
tx:
    .incbin "tx.bin"
.section .bss
.balign 4096
tables:
    .skip 12288
    .skip 4096
stack_top:
