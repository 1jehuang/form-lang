// Append to resident.h. A worker holds two independent continuations per
// lane. Only this worker ever writes either page, through ticket retirement.
typedef struct { uint id, tag, kind, pos, stride; } Job;
#define INPUTS uint n, uint m, G const uint *ids, G uint *tags, G uint *pages, \
               G const uint *heads, G const ushort *table
#define LOAD(j,cold) take_job(j,n,m,ids,tags,heads,cold)
FN Job take_job(uint j, uint n, uint m, G const uint *ids, G const uint *tags,
                G const uint *heads, uint cold) {
    Job a = {n,0,RAW,0,1};
    if (j >= m) return a;
    // A tag-buffer alias denotes an implicit identity queue. An explicit
    // permutation may also schedule all n actors (online grouping).
    a.id = ids == tags ? j : ids[j];
    a.tag = tags[a.id];
    if (cold) {
        uint h = heads[a.id];
        a.pos = OFFSET(h);
        a.kind = KIND(h);
    } else {
        a.pos = HOT(a.id,0,n);
#ifndef CPU
        a.stride = n;
#endif
    }
    return a;
}
FN uint runnable(uint t) { return FUEL(t) && PC(t) < LENGTH(t); }

// Bin on device without transposing or moving private bytes. One dormant
// bucket, five roles times eight possible nonempty turn counts. Each
// reservation is a distinct rank within its bucket. Only a launch boundary
// separates producers from consumers, never a global spin barrier.
KERNEL reset_bins(G uint *hist) {
    EACH(41) { hist[i] = 0; }
}
KERNEL classify(uint n, G const uint *tags, G uint *hist, G uint *ranks) {
    EACH(n) {
        uint t = tags[i], role = STATE(t) < 10 ? 0 : STATE(t)-9;
        uint take = grant(LENGTH(t)-PC(t),FUEL(t));
        uint bin = take ? 8*role+(take+31)/32 : 0;
        ranks[i] = (ADD(hist+bin,1) << 6) | bin;
    }
}
KERNEL reorder(uint n, G const uint *hist, G const uint *ranks, G uint *ids) {
    EACH(n) {
        uint bin = ranks[i] & 63, pos = ranks[i] >> 6;
        for (uint k = 0; k < bin; ++k) pos += hist[k];
        ids[pos] = i;
    }
}

// Read-modify-write only the affected words, including unaligned yields.
// Table entries 14*256 onward are the very same counter transitions in
// palette coordinates. All 16 symbols have outputs in this alphabet.
FN uint counter(uint s, uint pc, uint end, G uint *p, uint stride,
                G const ushort *table, uint bits) {
    uint width = 32/bits, mask = (1u << bits)-1;
    for (uint j = pc/width; j*width < end; ++j) {
        uint x = p[j*stride], y = x;
        for (uint k = 0; k < width; ++k) {
            if (j*width+k < pc || j*width+k >= end) continue;
            uint shift = k*bits;
            uint pair = table[(s << bits) | ((x >> shift) & mask)];
            s = pair >> 8;
            y = (y & ~(mask << shift)) | ((pair & mask) << shift);
        }
        p[j*stride] = y;
    }
    return s;
}
FN uint turn(Job a, uint quantum, G uint *pages, G const ushort *table, uint cold) {
    uint t = a.tag, pc = PC(t), len = LENGTH(t), fuel = FUEL(t), s = STATE(t);
    uint amount = grant(grant(len-pc, fuel), quantum);
    if (!amount) return t;
    Debit d = debit(len-pc, fuel, amount);
    uint end = len - d.left;
    if (cold && a.kind == PUBLIC) {
        // A stateless map of an immutable, byte-checked base. The cursor
        // denotes the transformed prefix. Thaw charges the actual map work.
    } else if (cold && a.kind == PALETTE) {
        if ((pc|end) & 1) s = counter(s,pc,end,pages+a.pos,1,table+14*256,4);
        else s = counter(s,pc/2,end/2,pages+a.pos,1,table+TWO_COMMANDS,8);
    } else if (cold && a.kind == SPARSE) {
        uint mask = pages[a.pos];
        for (uint b = pc/16; b*16 < end; ++b) {
            if (!((mask >> b) & 1)) continue;
            uint pos = a.pos + 1 + 4*POP(mask & ((1u << b)-1));
            for (uint k = 0; k < 4; ++k) {
                uint x = pages[pos+k];
                pages[pos+k] = partial_map(s,x,16*b+4*k,pc,end);
            }
        }
    } else if (s < 10) {
        s = counter(s,pc,end,pages+a.pos,a.stride,table,8);
    } else {
        uint j = pc/4, stop = end/4;
        if (pc & 3) {
            uint at = a.pos+j*a.stride;
            pages[at] = partial_map(s,pages[at],4*j,pc,end);
            ++j;
        }
        // The CPU compiler can vectorize the contiguous middle of a page.
        for (; j < stop; ++j) {
            uint at = a.pos+j*a.stride;
            pages[at] = mapped(s,pages[at]);
        }
        if (j*4 < end) {
            uint at = a.pos+j*a.stride;
            pages[at] = partial_map(s,pages[at],4*j,pc,end);
        }
    }
    return s | (end << 4) | (d.credit << 13) | (len << 22);
}

// Nonpersistent control. One whole request, or eight queued 32-byte launches.
KERNEL sweep(INPUTS, uint cold, uint quantum) {
    EACH(m) {
        Job a = LOAD(i,cold);
        tags[a.id] = turn(a,quantum,pages,table,cold);
    }
}

// Unlike a grid barrier, a worker needs no forward progress from any other
// group. One ticket covers two 32-actor cohorts. Never skip a collective for
// a ragged tail, an inert lane or a lane whose peer is still runnable.
#ifdef __CUDACC__
#define WORKERS uint lane = threadIdx.x & 31;
#define WORKER_ID (INDEX/32)
#define CLAIM __syncwarp(); uint p = lane == 0 ? ADD(control,1) : 0; p = __shfl_sync(~0u,p,0);
#define JOIN __syncwarp();
#define LANES
#elif defined(__OPENCL_C_VERSION__)
#define WORKERS __local uint ticket; uint lane = get_local_id(0);
#define WORKER_ID get_group_id(0)
#define CLAIM if (!lane) ticket = ADD(control,1); barrier(CLK_LOCAL_MEM_FENCE); uint p = ticket;
#define JOIN barrier(CLK_LOCAL_MEM_FENCE);
#define LANES
#else
#define WORKERS _Pragma("omp parallel") { uint lane = 0;
#define WORKER_ID omp_get_thread_num()
#define CLAIM uint p = ADD(control,1);
#define JOIN
#define LANES for (lane = 0; lane < 32; ++lane)
#endif

FN uint service_pair(uint j, INPUTS, uint cold, uint rounds, uint audit) {
    Job a = LOAD(j,cold), b = LOAD(j+32,cold);
    uint order = 1;
    // Register-resident two-slot run queue. A consumed turn goes behind the
    // other ready slot. No reactivation, mailbox or credit refill this epoch.
    for (uint k = 0; k < rounds; ++k) {
        uint x = runnable(a.tag), y = runnable(b.tag);
        if (!(x | y)) break;
        if (x) {
            a.tag = turn(a,32,pages,table,cold);
            if (audit) order *= 2;
        }
        if (y) {
            b.tag = turn(b,32,pages,table,cold);
            if (audit) order = order*2+1;
        }
    }
    if (a.id < n) tags[a.id] = a.tag;
    if (b.id < n) tags[b.id] = b.tag;
    return order;
}

// control[0] is the only scheduling state outside the workers. In audit
// mode also count each claim and retirement, log owners, terminal tickets
// and every nonempty turn in lane order. A trailing canary guards the log.
KERNEL serve(INPUTS, uint cold, uint rounds, G uint *control, uint audit) {
    uint pairs = (m+63)/64;
    WORKERS
    uint worker = WORKER_ID;
    for (;;) {
        CLAIM
        if (p >= pairs) {
            if (audit && !lane) control[1+35*pairs+worker] = p;
            break;
        }
        if (audit && !lane) {
            ADD(control+1+p,1);
            control[1+2*pairs+p] = worker;
        }
        LANES {
            uint log = service_pair(64*p+lane,n,m,ids,tags,pages,heads,table,cold,rounds,audit);
            if (audit) control[1+3*pairs+32*p+lane] = log;
        }
#ifdef CPU
        lane = 0;
#endif
        JOIN
        if (audit && !lane) ADD(control+1+pairs+p,1);
    }
#ifdef CPU
    }
#endif
}

#ifdef CPU
// Avoid an artificially serial CPU control: eight interleaved lookup chains
// per core on the uniform counter fixture, with the same packed register ABI.
KERNEL interleaved(uint n, G uint *tags, G uchar *pages, G const ushort *table) {
    EACH((n+7)/8) {
        // Keep eight independent chains even when the selected set is ragged.
        // Only the last partial tile needs a scalar cleanup.
        if (8*i+8 > n) {
            for (uint a = 8*i; a < n; ++a) {
                uint s = STATE(tags[a]);
                for (uint j = PC(tags[a]); j < 256; ++j) {
                    uint pair = table[256*s+pages[256*a+j]];
                    s = pair >> 8;
                    pages[256*a+j] = (uchar)pair;
                }
                tags[a] = s | (256u << 4) | (256u << 22);
            }
            continue;
        }
        uint s[8];
        for (uint k = 0; k < 8; ++k) s[k] = STATE(tags[i*8+k]);
        for (uint j = PC(tags[i*8]); j < 256; ++j) {
            #pragma GCC unroll 8
            for (uint k = 0; k < 8; ++k) {
                uint at = (i*8+k)*256+j;
                uint pair = table[256*s[k]+pages[at]];
                s[k] = pair >> 8;
                pages[at] = (uchar)pair;
            }
        }
        for (uint k = 0; k < 8; ++k) tags[i*8+k] = s[k] | (256u << 4) | (256u << 22);
    }
}
#endif
