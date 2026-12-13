#ifdef TEST_NARROW
#define vpxorq vpxor
#define vporq vpor
#define vpandq vpand
#define vmovdqu64 vmovdqu
#endif
// Same sweep ABI as myers.ll, eight independent patterns per ZMM register.
// Build a second, four-lane instance to test the instruction sequence on AVX2.
.intel_syntax noprefix
.text
.macro sweep name, bytes, scale, pv, mv, eq, xv, xh, mh, ph, pin, nin, tmp, ones
.globl \name
.type \name,@function
\name:
    vpxorq \mv, \mv, \mv
#ifdef TEST_NARROW
    vpcmpeqq \ones, \mv, \mv
#else
    vpternlogd \ones, \ones, \ones, 255
#endif
    vmovdqu64 \pv, \ones
    test rsi, rsi
    jz 2f
1:
    movzx eax, byte ptr [rdi]
    shl eax, \scale
    vmovdqu64 \eq, [rdx+rax]
    vmovdqu64 \pin, [rcx]
    vmovdqu64 \nin, [rcx+\bytes]
    vporq \xv, \eq, \mv
    vporq \eq, \eq, \nin
    vpandq \xh, \eq, \pv
    vpaddq \xh, \xh, \pv
    vpxorq \xh, \xh, \pv
    vporq \xh, \xh, \eq
    vpandq \mh, \xh, \pv
    vporq \ph, \xh, \pv
    vpxorq \ph, \ph, \ones
    vporq \ph, \ph, \mv
    vpsrlq \tmp, \ph, 63
    vmovdqu64 [rcx], \tmp
    vpsrlq \tmp, \mh, 63
    vmovdqu64 [rcx+\bytes], \tmp
    vpaddq \ph, \ph, \ph
    vpaddq \mh, \mh, \mh
    vporq \ph, \ph, \pin
    vporq \mh, \mh, \nin
    vpandq \mv, \xv, \ph
    vporq \pv, \xv, \ph
    vpxorq \pv, \pv, \ones
    vporq \pv, \pv, \mh
    add rcx, 2*\bytes
    inc rdi
    dec rsi
    jnz 1b
2:
    vmovdqu64 [r8], \pv
    vmovdqu64 [r8+\bytes], \mv
    vzeroupper
    ret
.size \name, .-\name
.endm
#ifdef TEST_NARROW
sweep narrow,32,5,ymm0,ymm1,ymm2,ymm3,ymm4,ymm5,ymm6,ymm7,ymm8,ymm9,ymm10
#else
sweep wide,64,6,zmm0,zmm1,zmm2,zmm3,zmm4,zmm5,zmm6,zmm7,zmm8,zmm9,zmm10
#endif
.section .note.GNU-stack,"",@progbits
