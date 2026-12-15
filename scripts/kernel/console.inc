# No failing path returns to intake or relies on a working stack. Only a
# fully drained service with verified erasure can signal success to QEMU.
.section .cleanup,"ax"
wipe:
    cli
    cld
    xor %eax, %eax
    movq $0, current
    movq $0, next
    movq $0, tss+4
    # Preserve page tables and the live code. The last range includes
    # job B, the controller stack, staged requests and the entire bank.
    .macro each_range op
    mov $0x600000, %edi
    mov $512, %ecx
    \op
    mov $dataA, %edi
    mov $(6*4096/8), %ecx
    \op
    mov $dataB, %edi
    mov $upper_words, %ecx
    \op
    .endm
    .macro zero_range
    rep stosq
    .endm
    .macro check_range
    repe scasq
    jne wipe_failed
    .endm
    each_range zero_range
    each_range check_range
    jmp finish
wipe_failed:
    mov $0x12, %ebx
finish:
    mov %ebx, %eax
    mov $pilot_top, %esp
    .irp r,ecx,edx,ebx,ebp,esi,edi,r8d,r9d,r10d,r11d,r12d,r13d,r14d,r15d
    xor %\r, %\r
    .endr
    out %eax, $0xf4
1:  hlt
    jmp 1b

# Keep the GDT and TSS at the common formboot addresses.
.data
.skip 112
