/* SysV AMD64: void trial_copy(void *dst, const void *src).
 * Requires DF clear and disjoint ordinary spans of at least 4096 bytes,
 * readable at src and writable at dst. Copies exactly those 4096 bytes
 * and writes no other memory. DF remains clear.
 */
.text
.globl trial_copy
.type trial_copy, @function
trial_copy:
    movl $4096, %ecx
    rep movsb
    ret
.size trial_copy, .-trial_copy
.section .note.GNU-stack,"",@progbits
