# Offline pilot for formboot/boot.S. Reuse ONE private ring-3 arena for
# both trusted channels. No user code runs between a reply and the next call.
# The existing service template and its proof pins are deliberately unchanged.
.section .user,"ax"
user_entry:
    call form_invoke
    int $0x81
    ud2
fault_probe:
    movq $1, A
    pushq $1
    ud2
timer_probe:
    movq $1, A
    pushq $1
1:  jmp 1b

.text
start_service:
    mov $pilot_top, %esp
    movq $0, jobB
    mov $dataA, %edi
    shr $3, %rdi
    mov $1024, %esi
    call form_reset
    # These probe entries are chosen by supervisor code, never packet bytes.
    movq $6, expected_vector
    call probe
    movq $32, expected_vector
    call probe
    movq $129, expected_vector
    call boot_cases
    cmp $1, %eax
    jne failed
    cmpq $4, pilot_calls
    jne failed
    call serial_cases
    cmp $1, %eax
    jne failed
    mov pilot_calls, %rax
    call hex
    jmp done

probe:
    xor %edi, %edi
    xor %esi, %esi
    xor %edx, %edx
    xor %ecx, %ecx
    jmp enter_guest

# SysV replacement for the caller side of form_invoke, linked only into
# this witness. Keep the private continuation off the job's interrupt stack.
.globl enter_guest
enter_guest:
    cmp $255, %rdi
    ja failed
    cmp $256, %rdx
    ja failed
    cmp %rcx, %rdx
    jne failed
    push %rbp
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    mov %rsp, pilot_sp
    mov %rdi, %r8
    mov %rdx, %r9
    shl $3, %rsi
    mov $dataA, %edi
    mov %rdx, %rcx
    rep movsq
    # Rebuild the entire saved register and IRET frame for this request.
    mov $jobA+TOP-FRAME, %edi
    mov $22, %ecx
    xor %eax, %eax
    rep stosq
    mov $jobA+TOP-FRAME, %edi
    mov %r8, 72(%rdi)           # saved RDI
    movq $(A/8), 80(%rdi)       # saved RSI, word address
    mov %r9, 88(%rdi)           # saved RDX
    mov %r9, 96(%rdi)           # saved RCX
    movq $user_entry, 136(%rdi)
    cmpq $6, expected_vector
    jne 1f
    movq $fault_probe, 136(%rdi)
1:  cmpq $32, expected_vector
    jne 2f
    movq $timer_probe, 136(%rdi)
2:
    movq $0x23, 144(%rdi)
    movq $0x202, 152(%rdi)
    movq $UTOP, 160(%rdi)
    movq $0x1b, 168(%rdi)
    movq $TICKS, jobA+40
    movq $jobA, jobA
    mov $jobA, %eax
    jmp resume

trace:
    mov expected_vector, %rax
    cmp %rax, 8+120(%rsp)
    jne failed
    ret

# Probes retire only on their exact vector. Real requests require normal
# exits. Unexpected control flow stops the test without another admission.
end_service:
    mov expected_vector, %rax
    cmp %rax, 8+120(%rsp)
    jne failed
    cmp $jobA, %rbx
    jne failed
    cmp $129, %rax
    je 1f
    cmpq $1, dataA
    jne failed
    cmpq $1, stackA+4096-8
    jne failed
    cmp $32, %rax
    jne 1f
    cmpq $0, jobA+40
    jne failed
1:
    mov 8+112(%rsp), %r12
    mov 8+88(%rsp), %r13
    mov pilot_sp, %rsp
    sub $8, %rsp
    mov $dataA, %edi
    shr $3, %rdi
    mov $1024, %esi
    call form_reset
    add $8, %rsp
    mov $dataA, %edi
    mov $1024, %ecx
    xor %eax, %eax
    repe scasq
    jne failed
    mov $jobA+TOP-FRAME, %edi
    mov $22, %ecx
    rep stosq
    movq $0, jobA
    cmpq $129, expected_vector
    jne 1f
    incq pilot_calls
1:  mov %r12, %rax
    mov %r13, %rdx
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    pop %rbp
    ret

.bss
.balign 16
expected_vector: .skip 8
.balign 16
pilot_sp: .skip 8
pilot_calls: .skip 8
.skip 16384
pilot_top:
.data
