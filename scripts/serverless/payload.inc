# r12 denotes the current private data page, not a caller-provided pointer.
# The launcher supplies three u64s and up to 256 data words. Code is shared RX.
.section .user,"ax"
user_entry:
    int $0x80                       # exercise resumption with a live page pointer
    mov (%r12), %rdi
    mov 8(%r12), %rdx
    mov 16(%r12), %rcx
    cmp $255, %rdi
    ja bad_input
    cmp $256, %rdx
    ja bad_input
    cmp $256, %rcx
    ja bad_input
    lea 24(%r12), %rsi
    shr $3, %rsi
    call form_invoke
    mov %rax, (%r12)
    mov %rdx, 8(%r12)
    int $0x81
bad_input:
    ud2

.text
trace:
    cmpq $128, 8+120(%rsp)
    je yielded
    cmpq $129, 8+120(%rsp)
    jne failed
    # Emit only the trusted slot id and validated response. Do not dereference
    # user-supplied registers or return register dumps on exceptions.
    mov 24(%rbx), %rsi
    cmpq $1, (%rsi)
    ja failed
    cmpq $255, 8(%rsi)
    ja failed
    cmpq $0, (%rsi)
    jne valid
    cmpq $0, 8(%rsi)
    jne failed
valid:
    mov 32(%rbx), %rax
    call hex
    mov (%rsi), %rax
    call hex
    mov 8(%rsi), %rax
    call hex
    mov $10, %al
    call putc
    # Clear the data and user stack through trusted supervisor aliases.
    # These are two contiguous pages in the shared bootstrap. Verify the
    # entire region is zero before scheduling the peer.
    sub $8, %rsp
    mov 24(%rbx), %rdi
    shr $3, %rdi
    mov $1024, %esi
    call form_reset
    add $8, %rsp
    mov 24(%rbx), %rdi
    mov $1024, %ecx
    xor %eax, %eax
    repe scasq
    jne failed
yielded:
    ret
