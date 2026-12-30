// A longer service interval. Admission promises 64 actors per physical tile,
// 1..16 independent 256-command messages each, all counter alphabet. Layout
// [tile][message][word][lane]. No dead slots, so omit per-message headers.
// Retain state across messages, return *every* reply in 4-bit coordinates.
KERNEL mailbox(uint actors, uint depth, G uint *states, G uint *pages,
               G const ushort *table, G uint *control) {
    WORKERS
    (void)worker;
    for (;;) {
        CLAIM
        if (p >= actors/64) break;
        LANES {
            uint i = 64*p+lane, x = states[i], y = states[i+32];
            for (uint m = 0; m < depth; ++m) {
                G uint *base = pages+(p*depth+m)*32*64+lane;
                uint pc = 0, fuel = 256;
                for (uint k = 0; k < 8; ++k) {
                    uint take = grant(grant(256-pc,fuel),32);
                    Debit d = debit(256-pc,fuel,take);
                    uint stop = 256-d.left;
                    x = counter(x,pc/2,stop/2,base,64,table+TWO_COMMANDS,8);
                    y = counter(y,pc/2,stop/2,base+32,64,table+TWO_COMMANDS,8);
                    pc = stop;
                    fuel = d.credit;
                }
            }
            states[i] = x;
            states[i+32] = y;
        }
#ifdef CPU
        lane = 0;
#endif
        JOIN
    }
#ifdef CPU
    }
#endif
}

#ifdef CPU
// Stronger CPU competitor: same nibble alphabet in tiled byte columns. No
// dependent memory loads. This specialization is differential-tested against the
// actual Form transition image for all 10 digits and all 16 command codes.
#ifdef __AVX2__
#include <immintrin.h>
#define LUT(...) _mm256_broadcastsi128_si256(_mm_setr_epi8(__VA_ARGS__))
FN __m256i command32(__m256i *s, __m256i op) {
    // wrap[(keep[op] & state) + bias[op]] with the offset chosen so that
    // decrement never goes negative. Only newline and 'x' are non-digit replies.
    __m256i keep = LUT(0,0,0,0,0,0,0,0,0,0,-1,-1,0,-1,-1,-1);
    __m256i bias = LUT(1,2,3,4,5,6,7,8,9,10,2,0,1,1,1,1);
    __m256i wrap = LUT(9,0,1,2,3,4,5,6,7,8,9,0,0,0,0,0);
    __m256i emit = LUT(-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,14,13);
    __m256i a = _mm256_and_si256(*s,_mm256_shuffle_epi8(keep,op));
    *s = _mm256_shuffle_epi8(wrap,_mm256_add_epi8(a,_mm256_shuffle_epi8(bias,op)));
    __m256i r = _mm256_shuffle_epi8(emit,op);
    return _mm256_blendv_epi8(r,*s,r);
}
#else
FN uchar command(uchar *s, uchar op) {
    uchar v = *s;
    v = op==10 ? (v==9 ? 0 : v+1) : v;
    v = op==11 ? (v==0 ? 9 : v-1) : v;
    v = op==12 ? 0 : v;
    v = op<10 ? op : v;
    *s = v;
    return op==14 ? 14 : op==15 ? 13 : v;
}
#endif
void mailbox_simd(uint actors, uint depth, uint *restrict states, uchar *restrict pages) {
    #pragma omp parallel for schedule(dynamic,2)
    for (uint p = 0; p < actors/64; ++p) {
        uchar s[64];
        for (uint i = 0; i < 64; ++i) s[i] = (uchar)states[p*64+i];
        for (uint j = 0; j < depth*128; ++j) {
            uchar *col = pages+(p*depth*128+j)*64;
#ifdef __AVX2__
            #pragma GCC unroll 2
            for (uint i = 0; i < 64; i += 32) {
                __m256i b = _mm256_loadu_si256((const __m256i *)(col+i));
                __m256i v = _mm256_loadu_si256((const __m256i *)(s+i));
                __m256i mask = _mm256_set1_epi8(15);
                __m256i lo = command32(&v,_mm256_and_si256(b,mask));
                __m256i hi = command32(&v,_mm256_and_si256(_mm256_srli_epi16(b,4),mask));
                _mm256_storeu_si256((__m256i *)(s+i),v);
                _mm256_storeu_si256((__m256i *)(col+i),_mm256_or_si256(lo,_mm256_slli_epi16(hi,4)));
            }
#else
            #pragma omp simd
            for (uint i = 0; i < 64; ++i) {
                uchar b = col[i], lo = command(&s[i],b&15);
                uchar hi = command(&s[i],b>>4);
                col[i] = lo | (hi<<4);
            }
#endif
        }
        for (uint i = 0; i < 64; ++i) states[p*64+i] = s[i];
    }
}
#endif
