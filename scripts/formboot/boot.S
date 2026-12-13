# Multiboot v1, flat protected mode, paging off. One CPU, only IRQ0 unmasked.
.section .multiboot,"a"
.long 0x1badb002, 0, -0x1badb002

.set A, 0x201000
.set B, 0x202000
.set UTOP, 0x205000
.set NX, 0x8000000000000000
.set FRAME, 22*8                 # 15 GPRs, vector, error, five iret words
.set TOP, 16384                  # job base to TSS.RSP0
.set TICKS, 3                    # total IRQ0 deliveries per job

.text
.code32
.globl _start
_start:
    cli
    cld
    lgdt gdtr
    mov $0x20, %eax              # PAE only (no global translations)
    mov %eax, %cr4
    mov $rootA, %eax
    mov %eax, %cr3
    mov $0xc0000080, %ecx
    rdmsr
    or $0x900, %eax              # LME, NXE
    wrmsr
    mov %cr0, %eax
    or $0x80010008, %eax         # PG, WP, TS (no lazy FP sharing)
    mov %eax, %cr0
    ljmp $8, $long_mode

.code64
long_mode:
    mov $16, %ax
    mov %ax, %ds
    mov %ax, %es
    mov %ax, %ss
    mov $jobA+TOP-FRAME, %esp
    mov $tss, %eax
    mov %ax, tss_desc+2
    shr $16, %eax
    mov %al, tss_desc+4
    mov %ah, tss_desc+7
    mov $40, %ax
    ltr %ax
    mov $idt, %edi
    mov $vectors, %esi
    mov $32, %ecx
1:  lodsl
    mov $0x8e00, %edx
    call gate
    loop 1b
    # EDI now points at vector 32. DPL0 interrupt gate, not a user INT.
    mov $timer_gate, %eax
    call gate
    mov $idt+128*16, %edi
    mov $yield_gate, %eax
    mov $0xee00, %edx
    call gate
    mov $exit_gate, %eax
    call gate
    lidt idtr

    mov $0x3fb, %dx              # COM1 divisor 1, 8N1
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
    # PIT channel 0, rate generator, divisor 59659 (~20 Hz). Program
    # before resetting the PICs to discard any initial rising edge.
    mov $0x34, %al
    out %al, $0x43
    mov $59659, %ax
    out %al, $0x40
    mov %ah, %al
    out %al, $0x40
    # Cascaded 8259s: vectors 32..47, slave on IRQ2, 8086 mode.
    mov $0x11, %al
    out %al, $0x20
    out %al, $0xa0
    mov $32, %al
    out %al, $0x21
    mov $40, %al
    out %al, $0xa1
    mov $4, %al
    out %al, $0x21
    mov $2, %al
    out %al, $0xa1
    mov $1, %al
    out %al, $0x21
    out %al, $0xa1
    mov $0xff, %al
    out %al, $0xa1
    mov $0xfe, %al
    out %al, $0x21
    # IF stays clear until IRETQ to ring 3.
.ifdef SERVICE
    call start_service
.endif
.ifdef CLONE_FIXTURE
    # Never schedule a child before its arena has been populated.
    movq $0, jobB
.endif
    mov $jobA, %eax
    jmp resume

gate:
    mov %ax, (%rdi)
    movw $8, 2(%rdi)
    mov %dx, 4(%rdi)
    shr $16, %eax
    mov %ax, 6(%rdi)
    add $16, %rdi
    ret

.section .rodata
vectors:
.text
.irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
    .pushsection .rodata
    .long trap\i
    .popsection
trap\i:
    .if \i==2 || \i==8 || \i==18  # NMI, double fault, machine check
    cld
    jmp failed
    .endif
    .if !(\i==8 || (\i>=10 && \i<=14) || \i==17 || \i==21 || \i==29 || \i==30)
    pushq $0
    .endif
    pushq $\i
    jmp interrupt
.endr
timer_gate:
    pushq $0
    pushq $32
    jmp interrupt
yield_gate:
    pushq $0
    pushq $128
    jmp interrupt
exit_gate:
    pushq $0
    pushq $129
interrupt:
    cld
    cmpq $0x23, 24(%rsp)         # never dispatch a kernel exception
    jne failed
    .irp r,rax,rbx,rcx,rdx,rsi,rdi,rbp,r8,r9,r10,r11,r12,r13,r14,r15
    push %\r
    .endr
    mov current, %rbx
    lea TOP-FRAME(%rbx), %rax
    cmp %rax, %rsp
    jne failed
    mov %cr3, %rax
    cmp 8(%rbx), %rax
    jne failed
    cmpq $32, 120(%rsp)
    jne synchronous
.ifdef SPINNER
    call trace_tick
.endif
    mov $0x20, %al
    out %al, $0x20               # master EOI, including the last tick
    jmp classify
synchronous:
    call trace

classify:
    # Timer delivery bypasses the invocation trace/reset hook.
    mov %rbx, %rdi
    mov 16(%rbx), %rsi
    xor %edx, %edx
    cmpq $128, 120(%rsp)
    je validate
    cmpq $32, 120(%rsp)
    jne dispatch
    decq 40(%rbx)                # private budget, never replenished on yield
    jz dispatch                  # exhausted: publish zero, never retry
validate:
    # A user can load an arbitrary (even noncanonical) RSP before INT.
    # Never risk a ring-0 IRET fault on a malformed continuation.
    cmpq $0x1b, 168(%rsp)
    jne dispatch
    cmpq $UTOP-4096, 160(%rsp)
    jb dispatch
    cmpq $UTOP, 160(%rsp)
    ja dispatch
    cmpq $0x200000, 136(%rsp)
    jb dispatch
    cmpq $0x201000, 136(%rsp)
    jae dispatch
    mov %rbx, %rdx
dispatch:
.ifdef SERVICE
    test %rdx, %rdx
    jnz 1f
    call end_service
    mov %rbx, %rdi
    mov 16(%rbx), %rsi
    xor %edx, %edx
1:
.endif
    mov $next, %ecx
    shr $3, %rdi
    shr $3, %rsi
    shr $3, %rcx
    call form_dispatch
    mov next, %rax
    test %rax, %rax
    jz done
resume:
    mov %rax, current
    mov 8(%rax), %rcx
    mov %rcx, %cr3
    lea TOP(%rax), %rsp
    mov %rsp, tss+4
    sub $FRAME, %rsp
    xor %eax, %eax
    mov %ax, %ds
    mov %ax, %es
    mov %ax, %fs
    mov %ax, %gs
    .irp r,r15,r14,r13,r12,r11,r10,r9,r8,rbp,rdi,rsi,rdx,rcx,rbx,rax
    pop %\r
    .endr
    add $16, %rsp
    iretq

.include "fixture.inc"
.include "console.inc"

.data
.balign 16
gdt:
    .quad 0, 0x00af9a000000ffff, 0x00cf92000000ffff
    .quad 0x00cff2000000ffff, 0x00affa000000ffff
tss_desc:
    .quad 0x890000000067, 0
gdtr:
    .word gdtr - gdt - 1
    .long gdt
idtr:
    .word 4095
    .quad idt
.balign 16
tss:
    .zero 102
    .word 104                    # I/O bitmap outside limit: deny
current: .quad 0
next: .quad 0
.balign 4096
idt: .zero 4096

# Separate complete walks. Supervisor aliases include both backing pages.
.globl dataA, dataB, stackA, stackB
.macro space id, peer, va, cap, fit
.balign 4096
root\id: .quad l3\id + 7
.balign 4096
l3\id: .quad l2\id + 7
.balign 4096
l2\id: .quad 0x83, l1\id + 7
.ifdef SERVICE
    .quad NX + 0x400083, NX + 0x600083  # supervisor only, quota metadata
.endif
.balign 4096
l1\id:
    .quad 0x200005               # shared user RX
    .if \va == B
    .quad 0
    .endif
    .quad data\id + NX + 7
    .if \va == A
    .quad 0                     # no peer B mapping
    .endif
    .quad 0, stack\id + NX + 7  # guard, private RW stack, guard
.balign 4096
data\id:
    .quad \va+128, \cap, -1, 0, \fit, \cap-\fit+1, \cap-\fit
.balign 4096
stack\id: .zero 4096
job\id:
    .quad job\id, root\id, job\peer, data\id, \va
    .quad TICKS
    .zero TOP-FRAME-48
    .quad 0,0,0,\va              # r15..r12
    .zero 11*8 + 16
    .quad user_entry, 0x23, 0x202, UTOP, 0x1b
.endm
space A,B,A,64,24
space B,A,B,96,16
.section .note.GNU-stack,"",@progbits
