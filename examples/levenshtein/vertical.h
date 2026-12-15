#ifndef FORM_LEVENSHTEIN_VERTICAL_H
#define FORM_LEVENSHTEIN_VERTICAL_H

#include <immintrin.h>

/* SysV x86-64, compile with -mavx2. YMM0..2 hold a = ~PH, b = MH and
   x = Eq | Mv. Require (b & a) == b. Return ~(x | ~a) | b in YMM0 and
   store x & ~a to the 32 writable bytes at negative (RDI, any alignment). */
extern __m256i form_vertical(__m256i a, __m256i b, __m256i x, void *negative);

#endif
