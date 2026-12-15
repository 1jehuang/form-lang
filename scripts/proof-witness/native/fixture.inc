# Offline pilot. Keep the test sequence out of the shared arena code.
.macro run_service
    call boot_cases
    cmp $1, %eax
    jne failed
    cmpq $4, pilot_calls
    jne failed
    call serial_cases
    cmp $1, %eax
    jne failed
    jmp pilot_success
.endm
.include "arena.inc"
