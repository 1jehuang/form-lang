# RV64I, little endian. QEMU virt reset jumps to the first instruction.
# No firmware calls, MMIO, or native execution of archive or generated code.
.option norvc
.option norelax
.equ result,  0x80010000
.equ path,    0x80011000
.equ archive, 0x81000000
.equ textbuf, 0x82000000
.equ codebuf, 0x83000000
.equ host,    0x8f000000
.equ guest,   0x97000000
.equ top,     0x9f000000
.equ arg,     host+9995*8
.globl _start
_start:
    li sp, archive
    lla a0, seed
    li a1, textbuf
    li a2, 131072
    jal file
    li a1, textbuf
    jal parse
    mv s6, a0
    lla a0, birth
    li a1, guest+524288*8
    li a2, 131072
    jal file
    mv a0, s6
    li a1, codebuf
    li a2, guest
    jal run
    li t0, guest+524285*8
    ld t1, 0(t0)
    bnez t1, fail
    ld a0, 16(t0)
    li t1, 16777216-1048576
    bgtu a0, t1, fail
    li a1, guest+1048576*8
    jal parse
    jal clear
    li a1, codebuf
    li a2, host
    jal run
fail:
    li t0, result
    li t1, 2
    sd t1, 0(t0)
park:
    wfi
    j park
seed: .asciz "bootstrap/registers-seed.form"
birth: .asciz "bootstrap/zero/birth.form"
.balign 4

# a0 exact name, a1 cell destination, a2 capacity -> a0 length.
# Trusted packed name/body pairs. Both strings end in NUL, empty name ends list.
file:
    li t0, 0xffefff
    bgtu a2, t0, fail
    slli t0, a2, 3
    add t0, a1, t0
    li t1, top
    bgeu t0, t1, fail
    li a3, archive
    li a4, archive+1048576
header:
    bgeu a3, a4, fail
    lbu t0, 0(a3)
    beqz t0, fail
    mv t1, a0
    li t2, 0
match:
    bgeu a3, a4, fail
    lb t0, 0(a3)
    bltz t0, fail
    addi a3, a3, 1
    bnez t2, 1f
    lbu t3, 0(t1)
    sub t2, t3, t0
    addi t1, t1, 1
1:
    bnez t0, match
    beqz t2, found
skip:
    bgeu a3, a4, fail
    lb t0, 0(a3)
    bltz t0, fail
    addi a3, a3, 1
    bnez t0, skip
    j header
found:
    li a0, 0
copy:
    bgeu a3, a4, fail
    lb t0, 0(a3)
    bltz t0, fail
    sd t0, 0(a1)
    beqz t0, copied
    beq a0, a2, fail
    addi a0, a0, 1
    addi a3, a3, 1
    addi a1, a1, 8
    j copy
copied:
    ret

# A block in a0 cells at a1 -> a0 words at codebuf.
parse:
    mv a7, ra
    slli a0, a0, 3
    add a2, a1, a0
    ld t0, 0(a1)
    li t1, 65
    bne t0, t1, fail
    addi a1, a1, 8
    jal number
    li t0, (host-codebuf)/32
    bgtu a0, t0, fail
    slli a3, a0, 2
    mv a4, a3
    li a5, codebuf
fields:
    beqz a4, parsed
    jal number
    sd a0, 0(a5)
    addi a5, a5, 8
    addi a4, a4, -1
    j fields
parsed:
    bne a1, a2, fail
    mv a0, a3
    jr a7
number:
    bgeu a1, a2, fail
    ld t0, 0(a1)
    addi a1, a1, 8
    li t1, 32
    beq t0, t1, digit
    li t1, 10
    bne t0, t1, fail
digit:
    li a0, 0
again:
    bgeu a1, a2, fail
    ld t0, 0(a1)
    addi t0, t0, -48
    li t1, 9
    bgtu t0, t1, fail
    slli t1, a0, 3
    slli a0, a0, 1
    add a0, a0, t1
    add a0, a0, t0
    addi a1, a1, 8
    beq a1, a2, done
    ld t0, 0(a1)
    li t1, 32
    bgtu t0, t1, again
done:
    ret
clear:
    li t0, guest
    li t1, top
1:
    .irp offset,0,8,16,24,32,40,48,56
    sd zero, \offset(t0)
    .endr
    addi t0, t0, 64
    bne t0, t1, 1b
    ret

# a0 program word count, a1 records, a2 RAM. Save caller machine
# across the only possible nesting (host requests one guest run).
run:
    addi sp, sp, -272
    sd ra, 216(sp)
    sd s0, 224(sp)
    sd s1, 232(sp)
    sd s2, 240(sp)
    sd s3, 248(sp)
    sd s4, 256(sp)
    mv t0, sp
    addi t1, sp, 216
1:
    sd zero, 0(t0)
    addi t0, t0, 8
    bne t0, t1, 1b
    andi t0, a0, 3
    bnez t0, fail
    mv s0, a2
    li s1, top
    sub s1, s1, s0
    srli s1, s1, 3
    mv s2, a1
    srli s3, a0, 2
    li s4, 0
    j fetch
advance:
    addi s4, s4, 1
fetch:
    bgtu s4, s3, fail
    beq s4, s3, halt
    slli t0, s4, 5
    add t0, s2, t0
    ld a0, 0(t0)
    ld a1, 8(t0)
    ld a2, 16(t0)
    ld a3, 24(t0)
    li t0, 7
    beq a0, t0, jump
    li t1, 26
    bgtu a1, t1, fail
    slli a1, a1, 3
    add a1, sp, a1
    li t0, 6
    beq a0, t0, branch
    beqz a0, put
    bgtu a2, t1, fail
    slli a2, a2, 3
    add a2, sp, a2
    ld a2, 0(a2)
    li t0, 4
    beq a0, t0, store
    li t0, 3
    beq a0, t0, load
    bgtu a3, t1, fail
    slli a3, a3, 3
    add a3, sp, a3
    ld a3, 0(a3)
    li t0, 2
    beq a0, t0, minus
    li t0, 1
    bne a0, t0, fail
    add a2, a2, a3
    bltu a2, a3, fail
    j put
minus:
    bgeu a2, a3, 1f
    mv a2, a3
1:
    sub a2, a2, a3
    j put
load:
    bgeu a2, s1, fail
    slli a2, a2, 3
    add a2, s0, a2
    ld a2, 0(a2)
put:
    sd a2, 0(a1)
    j advance
halt:
    ld ra, 216(sp)
    ld s0, 224(sp)
    ld s1, 232(sp)
    ld s2, 240(sp)
    ld s3, 248(sp)
    ld s4, 256(sp)
    addi sp, sp, 272
    ret
branch:
    ld t0, 0(a1)
    bnez t0, advance
    mv a1, a2
    mv a2, a3
jump:
    bnez a1, back
    add s4, s4, a2
    bltu s4, a2, fail
    j fetch
back:
    li t0, 1
    bne a1, t0, fail
    sub s4, s4, a2
    j fetch
store:
    ld a1, 0(a1)
    bgeu a1, s1, fail
    slli t0, a1, 3
    add t0, s0, t0
    sd a2, 0(t0)
    li t0, 9999
    bne a1, t0, advance
    li t0, host
    bne s0, t0, advance
    li t0, 1
    bne a2, t0, params
    jal clear
    j advance
params:
    li t0, arg
    ld a1, 0(t0)
    ld a0, 8(t0)
    bgeu a1, s1, fail
    sub t1, s1, a1
    slli a1, a1, 3
    add a1, s0, a1
    li t2, 2
    beq a2, t2, input
    bgtu a0, t1, fail
    li t2, 4
    beq a2, t2, output
    li t2, 3
    bne a2, t2, fail
    li a2, guest
    jal run
    j advance
input:
    li t1, path
    li t2, path+4096
    li t3, top
    li t4, 127
name:
    beq t1, t2, fail
    beq a1, t3, fail
    ld t5, 0(a1)
    bgtu t5, t4, fail
    sb t5, 0(t1)
    addi a1, a1, 8
    addi t1, t1, 1
    bnez t5, name
    bgeu a0, s1, fail
    slli a1, a0, 3
    add a1, s0, a1
    li a0, path
    ld a2, 16(t0)
    jal file
    li t0, arg
    sd a0, 24(t0)
    j advance
output:
    li t0, result
    sd a1, 8(t0)
    slli a0, a0, 3
    sd a0, 16(t0)
    fence rw, rw
    li t1, 1
    sd t1, 0(t0)
    j park
