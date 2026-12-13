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

    mov $0x3fa, %edx
    mov $7, %al                 # enable and clear FIFOs
    out %al, %dx
    xor %esi, %esi
    call rx
    test %r8, %r8
    jnz fail
    mov $0xa5, %edi             # ready for one u16le length + payload
    call send
    xor %ebx, %ebx              # payload bytes received
    call receive
    cmp $1, %r8
    jne report
    mov %eax, %ebp
    call receive
    cmp $1, %r8
    jne report
    shl $8, %eax
    or %eax, %ebp
    mov $3, %r8d                # oversize, no payload reads
    cmp $256, %ebp
    ja report
    mov $1, %r8d
    mov $payload, %r12d
read_next:
    cmp %ebp, %ebx
    je report
    call receive
    cmp $1, %r8
    jne report
    mov %al, (%r12,%rbx)
    inc %ebx
    jmp read_next
report:
    mov %r8d, %ebp
    mov %ebp, %edi
    call send
    mov %ebx, %edi
    and $255, %edi
    call send
    mov %ebx, %edi
    shr $8, %edi
    call send
    cmp $1, %ebp
    jne done                    # never echo partial or stale bytes
    xor %ebp, %ebp
echo_next:
    cmp %ebx, %ebp
    je done
    movzbl (%r12,%rbp), %edi
    call send
    inc %ebp
    jmp echo_next
receive:
    mov $1000000, %esi
    jmp rx
send:
    mov $65536, %esi
    call tx
    cmp $1, %rax
    jne fail
    ret
done:
    mov $16, %al
    jmp exit
fail:
    mov $17, %al
exit:
    out %al, $0xf4
    hlt
rx:
    .incbin "rx.bin"
tx:
    .incbin "tx.bin"
.section .bss
.balign 4096
tables:
    .skip 12288
payload:
    .skip 256
    .skip 4096
stack_top:
