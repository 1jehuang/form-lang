.text
.p2align 5
.globl form_race_sum
.type form_race_sum,@function
form_race_sum:
    cmp rsi, 512
    je form_aligned_sum
    .byte 49,192,72,133,246,116,12,72,3,7,72,131,199,8,72,255,206,117,244,195
.size form_race_sum, .-form_race_sum
