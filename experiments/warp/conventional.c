// CPU alternatives for the same packed tags and 256-byte private pages.
// Each frame has a private span. Store raw when compression would expand it.
#include <lz4.h>
#include <zstd.h>
#include <string.h>
enum { FRAME = 256, BYTES = 256*FRAME };

uint encode(uint n, const uchar *src, uint *dir, uchar *out, uint zstd) {
    uint next = 0, error = 0;
    #pragma omp parallel reduction(|:error)
    {
        uchar buf[ZSTD_COMPRESSBOUND(BYTES)];
        ZSTD_CCtx *ctx = zstd ? ZSTD_createCCtx() : NULL;
        #pragma omp for schedule(static)
        for (uint i = 0; i < (n+FRAME-1)/FRAME; ++i) {
            uint bytes = (n-i*FRAME)*256;
            if (bytes > BYTES) bytes = BYTES;
            const uchar *p = src+i*BYTES;
            uint size;
            if (zstd) {
                // Enough room to distinguish an incompressible record from
                // an error, even for a short last block.
                size_t got = ctx ? ZSTD_compressCCtx(ctx,buf,sizeof(buf),p,bytes,1) : 0;
                if (!got || ZSTD_isError(got)) { error = 1; continue; }
                size = got < bytes ? (uint)got : 0;
            } else {
                size = LZ4_compress_default((const char *)p,(char *)buf,bytes,bytes-1);
            }
            uint stored = size ? size : bytes;
            uint pos = ADD(&next,stored);
            dir[i*2] = pos;
            dir[i*2+1] = stored;
            memcpy(out+pos,size ? buf : p,stored);
        }
        if (ctx) ZSTD_freeCCtx(ctx);
    }
    return error ? 0 : next;
}

// Selected IDs arrive in ascending order for every backend. Decompress
// each touched frame once, not once per actor. One actor needs no team.
uint decode(uint n, uint m, const uint *ids, const uint *tags, const uint *dir,
            const uchar *src, uint *out, uchar *dst, uint zstd) {
    uint error = 0, jobs = m == n ? (n+FRAME-1)/FRAME : m;
    #pragma omp parallel if(jobs > 1) reduction(|:error)
    {
        uchar buf[ZSTD_COMPRESSBOUND(BYTES)];
        ZSTD_DCtx *ctx = zstd ? ZSTD_createDCtx() : NULL;
        #pragma omp for schedule(static)
        for (uint j = 0; j < jobs; ++j) {
            uint i = m == n ? j : ids[j]/FRAME;
            if (m != n && j && ids[j-1]/FRAME == i) continue;
            uint bytes = (n-i*FRAME)*256;
            if (bytes > BYTES) bytes = BYTES;
            const uchar *p = src+dir[2*i];
            uint size = dir[2*i+1];
            uchar *block = m == n ? dst+i*BYTES : buf;
            if (size == bytes) {
                if (m == n) memcpy(block,p,bytes);
            } else {
                if (zstd) {
                    if (!ctx || ZSTD_decompressDCtx(ctx,block,bytes,p,size) != bytes) error = 1;
                } else if (LZ4_decompress_safe((const char *)p,(char *)block,size,bytes) != (int)bytes) {
                    error = 1;
                }
                p = block;
            }
            if (m == n) {
                memcpy(out+i*FRAME,tags+i*FRAME,bytes/64);
            } else {
                for (uint k = j; k < m && ids[k]/FRAME == i; ++k) {
                    out[k] = tags[ids[k]];
                    memcpy(dst+k*256,p+(ids[k]%FRAME)*256,256);
                }
            }
        }
        if (ctx) ZSTD_freeDCtx(ctx);
    }
    return error;
}

// Strong CPU control: private, contiguous byte pages, one role dispatch per
// actor, SIMD across map bytes and dynamic balancing of long counter chains.
void native(uint n, uint *restrict tags, uchar *restrict pages,
            const ushort *restrict table, uint quantum) {
    #pragma omp parallel for schedule(dynamic,128)
    for (uint i = 0; i < n; ++i) {
        uint t = tags[i], s = STATE(t), pc = PC(t), fuel = FUEL(t), len = LENGTH(t);
        uint take = grant(grant(len-pc,fuel),quantum);
        if (!take) continue;
        uchar *restrict p = pages+256*i+pc;
        if (s == 10) {
            #pragma omp simd
            for (uint j = 0; j < take; ++j)
                p[j] -= (uchar)(p[j]-97) < 26 ? 32 : 0;
        } else if (s == 11) {
            #pragma omp simd
            for (uint j = 0; j < take; ++j)
                p[j] += (uchar)(p[j]-65) < 26 ? 32 : 0;
        } else if (s == 12) {
            #pragma omp simd
            for (uint j = 0; j < take; ++j) {
                uchar b = (p[j] | 32)-97;
                p[j] += b < 13 ? 13 : b < 26 ? -13 : 0;
            }
        } else if (s == 13) {
            #pragma omp simd
            for (uint j = 0; j < take; ++j)
                p[j] = (uchar)(p[j]-48) < 10 ? 35 : p[j];
        } else {
            for (uint j = 0; j < take; ++j) {
                uint pair = table[s*256+p[j]];
                p[j] = (uchar)pair;
                s = pair >> 8;
            }
        }
        tags[i] = s | ((pc+take)<<4) | ((fuel-take)<<13) | (len<<22);
    }
}
