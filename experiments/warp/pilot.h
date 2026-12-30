// Form Warp measurement pilot only. Compiled as both OpenCL C 1.2 and C11.
// Trusted inputs: n <= 2^20, one private page/actor, checked host shapes and
// finite table. No guest pointers or tenant-supplied executables.
#ifdef __OPENCL_C_VERSION__
#define KERNEL __kernel
#define GLOBAL __global
#define EACH for (uint i = get_global_id(0); i < n; i += get_global_size(0))
#define AT(i, column, width) ((column) * n + (i))
#else
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef uint8_t uchar;
typedef uint16_t ushort;
typedef uint32_t uint;
typedef uint64_t ulong;
#define KERNEL
#define GLOBAL
#define EACH _Pragma("omp parallel for schedule(dynamic, (n < 4096 ? 1 : 64))") for (uint i = 0; i < n; ++i)
#define AT(i, column, width) ((i) * (width) + (column))
#define popcount __builtin_popcount
int team(int threads) {
    omp_set_dynamic(0);
    omp_set_num_threads(threads);
    int actual = 0;
    #pragma omp parallel
    {
        #pragma omp single
        actual = omp_get_num_threads();
    }
    return actual;
}
#endif

/* FORM_GRANT */

#ifndef __OPENCL_C_VERSION__
// Stronger control for the full-counter fixture. All lanes start at pc=0
// with fuel=length=quantum=256. Interleave independent recurrence chains
// on each CPU core so a single table lookup doesn't serialize that core.
void counter8(uint n, ulong *restrict regs, uchar *restrict page,
              const ushort *restrict table) {
    #pragma omp parallel for schedule(dynamic, 8)
    for (uint i = 0; i < n; i += 8) {
        uint state[8];
        for (uint k = 0; k < 8; ++k) state[k] = regs[4*(i+k)];
        for (uint j = 0; j < 256; ++j) {
            #pragma GCC unroll 8
            for (uint k = 0; k < 8; ++k) {
                uint at = 256*(i+k) + j;
                uint pair = table[256*state[k] + page[at]];
                page[at] = (uchar)pair;
                state[k] = pair >> 8;
            }
        }
        for (uint k = 0; k < 8; ++k) {
            regs[4*(i+k)] = state[k];
            regs[4*(i+k)+1] = 256;
            regs[4*(i+k)+2] = 0;
        }
    }
}
#endif

#define REG(j) regs[AT(i, j, 4)]
#define BYTE(j) page[AT(i, j, 256)]

// Each lane owns one cursor, budget and payload. The table's high byte is
// next state, the low byte is the in-place replacement for this command.
KERNEL void dispatch(uint n, GLOBAL ulong *regs, GLOBAL uchar *page,
                     GLOBAL const ushort *table, uint quantum) {
    EACH {
        uint state = REG(0), pc = REG(1), fuel = REG(2), len = REG(3);
        uint take = grant(grant(len - pc, fuel), quantum);
        if (state >= 10) {
            // The four stateless maps are fixed points of the state projection.
            for (uint j = pc; j < pc + take; ++j)
                BYTE(j) = (uchar)table[256 * state + BYTE(j)];
        } else {
            for (uint j = pc; j < pc + take; ++j) {
                uint pair = table[256 * state + BYTE(j)];
                BYTE(j) = (uchar)pair;
                state = pair >> 8;
            }
        }
        REG(0) = state;
        REG(1) = pc + take;
        REG(2) = fuel - take;
    }
}

// Packed registers in one word. Directory columns: tag, nonzero-block
// bitmap and offset (in blocks). Keep all bytes, even behind the cursor.
KERNEL void pack(uint n, GLOBAL const ulong *regs, GLOBAL const uchar *page,
                 GLOBAL uint *dir, GLOBAL uchar *payload, GLOBAL uint *count) {
    EACH {
        dir[i] = (uint)(REG(0) | REG(1) << 4 | REG(2) << 13 | REG(3) << 22);
        uint mask = 0;
        for (uint b = 0; b < 16; ++b) {
#ifdef __OPENCL_C_VERSION__
            uint any_byte = 0;
            for (uint k = 0; k < 16; ++k) any_byte |= BYTE(16*b + k);
#else
            ulong words[2];
            memcpy(words, &BYTE(16*b), sizeof words);
            ulong any_byte = words[0] | words[1];
#endif
            mask |= (uint)(any_byte != 0) << b;
        }
        dir[n + i] = mask;
#ifdef __OPENCL_C_VERSION__
        // A relaxed reservation gives disjoint spans. No one reads the
        // directory or payload until this entire command has completed.
        uint pos = atomic_add(count, popcount(mask));
        dir[2*n + i] = pos;
#else
    }
    // Avoid a contended global CPU atomic by scanning the small directory.
    uint next = 0;
    for (uint i = 0; i < n; ++i) {
        dir[2*n + i] = next;
        next += popcount(dir[n + i]);
    }
    *count = next;
    EACH {
        uint mask = dir[n + i], pos = dir[2*n + i];
#endif
        for (uint b = 0; b < 16; ++b) {
            if (!(mask & (1u << b))) continue;
#ifdef __OPENCL_C_VERSION__
            for (uint k = 0; k < 16; ++k) payload[16*pos + k] = BYTE(16*b + k);
#else
            memcpy(payload + 16*pos, &BYTE(16*b), 16);
#endif
            ++pos;
        }
    }
}

// Restore only our own validated directory. This is not a parser for files.
KERNEL void restore(uint n, GLOBAL ulong *regs, GLOBAL uchar *page,
                    GLOBAL const uint *dir, GLOBAL const uchar *payload) {
    EACH {
        uint tag = dir[i], mask = dir[n + i], pos = dir[2*n + i];
        REG(0) = tag & 15;
        REG(1) = (tag >> 4) & 511;
        REG(2) = (tag >> 13) & 511;
        REG(3) = tag >> 22;
        for (uint b = 0; b < 16; ++b) {
            uint live = (mask >> b) & 1;
#ifdef __OPENCL_C_VERSION__
            for (uint k = 0; k < 16; ++k)
                BYTE(16*b + k) = live ? payload[16*pos + k] : 0;
#else
            if (live) memcpy(&BYTE(16*b), payload + 16*pos, 16);
            else memset(&BYTE(16*b), 0, 16);
#endif
            pos += live;
        }
    }
}
