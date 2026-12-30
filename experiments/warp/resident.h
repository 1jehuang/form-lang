// Form Warp native measurement pilot: CUDA (NVRTC), OpenCL C 1.2 or C11.
// Trusted, validated, little-endian arenas only. No external image parser.
#if defined(__CUDACC__)
#define KERNEL extern "C" __global__ void
#define FN static __device__ __forceinline__
#define G
#define INDEX (blockIdx.x * blockDim.x + threadIdx.x)
#define EACH(n) uint i = INDEX; if (i < (n))
#define ADD atomicAdd
#define POP __popc
#elif defined(__OPENCL_C_VERSION__)
#define KERNEL __kernel void
#define FN static inline
#define G __global
#define EACH(n) uint i = get_global_id(0); if (i < (n))
#define ADD atomic_add
#define POP popcount
#else
#include <stdint.h>
#include <omp.h>
#define CPU
#define KERNEL void
#define FN static inline
#define G
#define EACH(n) _Pragma("omp parallel for schedule(static)") for (uint i = 0; i < (n); ++i)
#define POP __builtin_popcount
FN unsigned ADD(unsigned *p, unsigned n) {
    return __atomic_fetch_add(p, n, __ATOMIC_RELAXED);
}
int team(int n) {
    omp_set_dynamic(0);
    omp_set_num_threads(n);
    int actual = 0;
    #pragma omp parallel
    {
        #pragma omp single
        actual = omp_get_num_threads();
    }
    return actual;
}
#endif
#ifndef __OPENCL_C_VERSION__
typedef unsigned char uchar;
typedef unsigned short ushort;
typedef unsigned int uint;
#endif

typedef struct { uint left, credit; } Debit;
/* FORM_ROWS */

// Four bytes per load. Force the high bit before subtraction to prevent
// borrow between bytes, and reject bytes whose original high bit was set.
FN uint within(uint x, uint lo, uint end) {
    uint y = x | 0x80808080u;
    return ((y - lo*0x01010101u) & ~(y - end*0x01010101u) & ~x & 0x80808080u) >> 7;
}
FN uint mapped(uint s, uint x) {
    if (s == 10) return x ^ (within(x, 97, 123) << 5);
    if (s == 11) return x ^ (within(x, 65, 91) << 5);
    if (s == 12) {
        uint y = x | 0x20202020u;
        return x + 13*within(y, 97, 110) - 13*within(y, 110, 123);
    }
    uint mask = 255*within(x, 48, 58);
    return (x & ~mask) | (0x23232323u & mask);
}
FN uint first_bytes(uint pos, uint end) {
    return end <= pos ? 0 : end >= pos+4 ? ~0u : (1u << (8*(end-pos)))-1;
}
FN uint partial_map(uint s, uint x, uint pos, uint start, uint end) {
    uint mask = first_bytes(pos, end) ^ first_bytes(pos, start);
    return x ^ ((x ^ mapped(s, x)) & mask);
}
FN uint image_word(G const uchar *p, uint s, uint pos, uint pc) {
    p += pos;
    uint x = p[0] | ((uint)p[1]<<8) | ((uint)p[2]<<16) | ((uint)p[3]<<24);
    return pos >= pc ? x : partial_map(s, x, pos, 0, pc);
}

// Directory: one 4/9/9/9 tag and a 3/29 kind/offset. Counts and private
// offsets are in 32-bit words. PUBLIC alone references a shared byte offset.
#define RAW 0u
#define PREFIX 1u
#define SPARSE 2u
#define PALETTE 3u
#define PUBLIC 4u
#define OFFSET(h) ((h) & 0x1fffffffu)
#define KIND(h) ((h) >> 29)
#define STATE(t) ((t) & 15u)
#define PC(t) (((t) >> 4) & 511u)
#define FUEL(t) (((t) >> 13) & 511u)
#define LENGTH(t) ((t) >> 22)
#ifdef CPU
#define HOT(i,j,n) ((i)*64+(j))
#else
#define HOT(i,j,n) ((j)*(n)+(i))
#endif

typedef struct { uint kind, words, mask, origin; } Draft;
FN Draft plan(uint i, uint n, uint tag, G const uint *hot, G const uchar *alphabet,
              G const uchar *image, uint period) {
    (void)n;
    uint s = STATE(tag), prefix = (LENGTH(tag)+3)/4;
    uint diff = 0, tail = 0, mask = 0, invalid = 0;
    uint origin = period ? (i*256) % period : 0;
    for (uint b = 0; b < 16; ++b) {
        uint nonzero = 0;
        for (uint k = 0; k < 4; ++k) {
            uint j = 4*b+k, x = hot[HOT(i,j,n)];
            nonzero |= x;
            if (j >= prefix) tail |= x;
            if (s < 10) {
                // A command page is eligible only if *every* byte fits.
                if (invalid < 16)
                    for (uint z = 0; z < 32; z += 8) invalid |= alphabet[(x >> z) & 255];
            } else if (period) {
                diff |= x ^ image_word(image+origin, s, 4*j, PC(tag));
            }
        }
        mask |= (uint)(nonzero != 0) << b;
    }
    Draft d = {RAW, 64, mask, origin};
    if (!tail && prefix < 64) { d.kind = PREFIX; d.words = prefix; }
    if (s < 10 && invalid < 16 && d.words > 32) { d.kind = PALETTE; d.words = 32; }
    // Counter(0x00) emits '?', so zero elision is not closed for counters.
    uint sparse = 1 + 4*POP(mask);
    if (s >= 10 && sparse < d.words) { d.kind = SPARSE; d.words = sparse; }
    if (s >= 10 && period && !diff) { d.kind = PUBLIC; d.words = 0; }
    return d;
}
FN void store_page(uint i, uint n, Draft d, uint pos, G const uint *hot,
                   G uint *heads, G uint *pool, G const uchar *alphabet) {
    (void)n;
    heads[i] = (d.kind << 29) | (d.kind == PUBLIC ? d.origin : pos);
    if (d.kind == SPARSE) {
        pool[pos++] = d.mask;
        for (uint b = 0; b < 16; ++b) if ((d.mask >> b) & 1)
            for (uint k = 0; k < 4; ++k) pool[pos++] = hot[HOT(i,4*b+k,n)];
    } else if (d.kind == PALETTE) {
        for (uint j = 0; j < 64; j += 2) {
            uint y = 0;
            for (uint k = 0; k < 2; ++k) {
                uint x = hot[HOT(i,j+k,n)];
                for (uint z = 0; z < 4; ++z)
                    y |= (uint)alphabet[(x >> (8*z)) & 255] << (k*16+4*z);
            }
            pool[pos++] = y;
        }
    } else {
        for (uint j = 0; j < d.words; ++j) pool[pos+j] = hot[HOT(i,j,n)];
    }
}
KERNEL freeze(uint n, G const uint *tags, G const uint *hot, G uint *heads,
              G uint *pool, G uint *count, G const uchar *alphabet,
              G const uchar *image, uint period) {
#ifdef CPU
    // One reservation per 32 pages. Do not serialize an entire CPU team on
    // a single atomic per actor. Reuse the already packed register words.
    EACH((n+31)/32) {
        Draft d[32];
        uint first = i*32, end = n-first < 32 ? n-first : 32, words = 0;
        for (uint k = 0; k < end; ++k) {
            d[k] = plan(first+k,n,tags[first+k],hot,alphabet,image,period);
            words += d[k].words;
        }
        uint pos = words ? ADD(count, words) : 0;
        for (uint k = 0; k < end; ++k) {
            store_page(first+k,n,d[k],pos,hot,heads,pool,alphabet);
            pos += d[k].words;
        }
    }
#elif defined(__CUDACC__)
    // One warp reservation, including ragged warps. Launch multiples of 32.
    uint i = INDEX, lane = i & 31;
    Draft d = {0,0,0,0};
    if (i < n) d = plan(i,n,tags[i],hot,alphabet,image,period);
    uint sum = d.words;
    for (uint k = 1; k < 32; k *= 2) {
        uint v = __shfl_up_sync(~0u, sum, k);
        if (lane >= k) sum += v;
    }
    uint pos = lane == 31 && sum ? ADD(count, sum) : 0;
    pos = __shfl_sync(~0u, pos, 31) + sum - d.words;
    if (i < n) store_page(i,n,d,pos,hot,heads,pool,alphabet);
#else
    EACH(n) {
        Draft d = plan(i,n,tags[i],hot,alphabet,image,period);
        uint pos = d.words ? ADD(count, d.words) : 0;
        store_page(i,n,d,pos,hot,heads,pool,alphabet);
    }
#endif
}

// Finish directly from a read-only snapshot into the reply buffer. A null
// table specializes the same decoder to an exact restore without execution.
#define TWO_COMMANDS (14*256+10*16)
FN uint reply_word(uint x, uint at, uint pc, uint end, uint *s, G const ushort *table) {
    if (!table || at >= end || at+4 <= pc || pc == end) return x;
    if (*s >= 10) return partial_map(*s,x,at,pc,end);
    for (uint k = 0; k < 4; ++k) {
        if (at+k < pc || at+k >= end) continue;
        uint shift = 8*k, pair = table[256*(*s)+((x >> shift) & 255)];
        x = (x & ~(255u << shift)) | ((pair & 255) << shift);
        *s = pair >> 8;
    }
    return x;
}

// No writeback, ticket, temporary hot page or second dispatch. When m == n,
// identity order needs no ID array. The base image has a 256-byte wrap suffix.
#define RESTORE_ARGS uint n, uint m, G const uint *ids, G const uint *tags, \
                     G const uint *heads, G const uint *pool, G const uchar *alphabet, \
                     G const uchar *image, G uint *out, G uint *hot
FN void restore_page(uint i, RESTORE_ARGS, G const ushort *table) {
    uint id = m == n ? i : ids[i], tag = tags[id], h = heads[id], pos = OFFSET(h);
    uint pc = PC(tag), s = STATE(tag), len = LENGTH(tag), fuel = FUEL(tag);
    uint end = pc;
    if (table) {
        Debit d = debit(len-pc,fuel,grant(len-pc,fuel));
        end = len-d.left;
        fuel = d.credit;
    }
    if (KIND(h) == PUBLIC) {
        for (uint j = 0; j < 64; ++j)
            hot[HOT(i,j,m)] = image_word(image+pos, s, 4*j, end);
    } else if (KIND(h) == SPARSE) {
        uint mask = pool[pos++];
        for (uint b = 0; b < 16; ++b) {
            uint live = (mask >> b) & 1;
            for (uint k = 0; k < 4; ++k) {
                uint j = 4*b+k;
                hot[HOT(i,j,m)] = live ? reply_word(pool[pos+k],4*j,pc,end,&s,table) : 0;
            }
            pos += 4*live;
        }
    } else if (KIND(h) == PALETTE) {
        for (uint j = 0; j < 64; ++j) {
            uint y = pool[pos+j/2] >> (16*(j&1)), x = 0;
            // Compose four commands in palette coordinates. Unaligned edges
            // instead run individual byte transitions after expansion.
            uint whole = table && 4*j >= pc && 4*j+4 <= end;
            if (whole) {
                uint lo = table[TWO_COMMANDS+256*s+(y & 255)];
                uint hi = table[TWO_COMMANDS+256*(lo >> 8)+((y >> 8) & 255)];
                y = (lo & 255) | ((hi & 255) << 8);
                s = hi >> 8;
            }
            for (uint k = 0; k < 4; ++k)
                x |= (uint)alphabet[256+((y >> (4*k)) & 15)] << (8*k);
            hot[HOT(i,j,m)] = whole ? x : reply_word(x,4*j,pc,end,&s,table);
        }
    } else {
        uint words = KIND(h) == RAW ? 64 : (len+3)/4;
        for (uint j = 0; j < 64; ++j)
            hot[HOT(i,j,m)] = j < words ? reply_word(pool[pos+j],4*j,pc,end,&s,table) : 0;
    }
    out[i] = s | (end << 4) | (fuel << 13) | (len << 22);
}
KERNEL thaw(RESTORE_ARGS) {
    EACH(m) { restore_page(i,n,m,ids,tags,heads,pool,alphabet,image,out,hot,0); }
}
KERNEL thaw_run(RESTORE_ARGS, G const ushort *table) {
    EACH(m) { restore_page(i,n,m,ids,tags,heads,pool,alphabet,image,out,hot,table); }
}
#undef RESTORE_ARGS
