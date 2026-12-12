# Two single-use lanes. Protected slot rows and CUR are supervisor-only.
# These offsets are word indices in KAdmission: rec t = 64 + 4*t,
# row t = 262208 + 7*t. Only the two boot lanes are backed here.
.set ACCOUNT, 0x400000
.set CURRENT_WORD, ACCOUNT+60*8
.set ROW0, ACCOUNT+262208*8

.macro decision id, op
    xor %edi, %edi                       # initial slot epoch, single-use boot
    mov reservation\id, %rsi
    mov $ACCOUNT, %edx
    call kadmission_\id\()_0_\op
.endm

.macro start_lane id, data
    movq $(64+4*\id), CURRENT_WORD
    movq $257, ROW0+56*\id
    mov \data+16, %rax                   # untrusted instruction budget
    cmp $256, %rax
    ja failed
    inc %rax                              # include one unit of fixed overhead
    mov %rax, reservation\id
    decision \id, reserve
    cmp $1, %rax
    jne failed
    decision \id, dispatch
    cmp $1, %rax
    jne failed
.endm

.macro end_lane id
    movq $(64+4*\id), CURRENT_WORD
    decision \id, finish
    cmp $1, %rax
    jne failed
    cmpq $0, ROW0+56*\id+8              # back to idle
    jne failed
    cmpq $1, ROW0+56*\id+16             # epoch advanced
    jne failed
    cmpq $0, ROW0+56*\id+24             # no outstanding charge
    jne failed
    decision \id, reserve                # replay at retired epoch must fail
    test %rax, %rax
    jne failed
.endm

.text
start_service:
    sub $8, %rsp
    mov $(ROW0/8), %edi
    mov $14, %esi
    call form_reset
    start_lane 0, dataA
    start_lane 1, dataB
    add $8, %rsp
    ret

# Called exactly once per retired job, including timer and fault paths.
# The dispatcher rereads its arguments after this hook. RBX holds the TCB.
end_service:
    sub $8, %rsp
    mov 24(%rbx), %rdi
    shr $3, %rdi
    mov $1024, %esi
    call form_reset
    mov 24(%rbx), %rdi
    mov $1024, %ecx
    xor %eax, %eax
    repe scasq
    jne failed
    cmp $jobA, %rbx
    jne 1f
    end_lane 0
    jmp 2f
1:  cmp $jobB, %rbx
    jne failed
    end_lane 1
2:  add $8, %rsp
    ret

.data
.balign 8
reservation0: .quad 0
reservation1: .quad 0
