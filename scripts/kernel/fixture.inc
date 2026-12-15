# A service boot includes two destructive preflight tests before intake:
# forced #UD, then timer exhaustion. No peer chooses their entry points.
.macro run_service
    call resident_main
    cmp $1, %eax
    jne failed
    jmp clean_stop
    # Preserve the checked probe, enter, trace and end_service offsets.
    .org 0x3f5, 0xcc
.endm
.include "arena.inc"

# Only the controller calls here, never with a live job. Wait in CPL0
# for the next PIT tick instead of spinning on COM1 between batches. The
# normal timer entry expects a user frame. Replace it only with IF clear,
# then restore it before resuming the controller. Single CPU, IRQ0 only.
.text
.globl resident_idle
resident_idle:
    mov $idt+32*16, %edi
    mov $idle_tick, %eax
    mov $0x8e00, %edx
    call gate
    sti
    hlt
    cli
    mov $idt+32*16, %edi
    mov $timer_gate, %eax
    mov $0x8e00, %edx
    jmp gate

    .org 0x619, 0xcc
done:
failed:
    mov $0x11, %ebx
    jmp wipe
clean_stop:
    mov $0x10, %ebx
    jmp wipe

idle_tick:
    mov $0x20, %al
    out %al, $0x20
    iretq
    .org 0x65c, 0xcc
    .section .rodata
    .balign 32
