.syntax unified
.thumb
.text
# Virtual MPS3-AN547 only. Never used as a physical reset vector.
.Ltable:
    .word 0x20008000
    .word .Lreset - .Ltable + 1
    .rept 14
    .word .Lfault - .Ltable + 1
    .endr
.Lreset:
    mov.w r12, #0x20000000
    bl .Lrow0
.Lreturned:
    wfi
    b.n .Lreturned
.Lfault:
    b.n .Lfault
    nop
