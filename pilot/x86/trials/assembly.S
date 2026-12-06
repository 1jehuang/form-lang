.text
.globl trial_copy
.type trial_copy, @function
# SysV AMD64: RDI = dst, RSI = src, DF clear on entry and return.
# Safety: disjoint ordinary spans, 4096 readable bytes at src and
# 4096 writable bytes at dst, with no conflicting accesses.
# Writes only the destination span. No alignment requirement.
trial_copy:
    movl $512, %ecx
    rep movsq
    ret
.size trial_copy, .-trial_copy
.section .note.GNU-stack,"",@progbits
