// Native machine layer for the single-task, integer-only Form GPU target.
// All guest pointers are integers. Only this target layer can form a GPU
// pointer, after translation into the owning work-item's bounded allocation.
typedef struct {
    VM vm;
    RAM;
    global const ulong *noise;
    global const uchar *app;
    global uchar *out;
    global uchar *logbuf;
    uint cap, limit, entered, bulk;
    ulong sp;
} Device;

enum { BAD_DEPTH = 15, BAD_LIMIT, BAD_TARGET };
static inline ulong fault(Device *d, uint why) {
    d->vm.error = why;
    return 0;
}
// Propagate traps, non-returning hardware entries and budget failures all
// the way out of direct GPU calls. Count entries and loop headers, not ISA
// instructions. The bound is independent of the Form actor fuel ledger.
#define CHECK() do { if (d->vm.error || d->vm.done || d->entered) return 0; } while (0)
#define TICK() do { if (d->vm.steps >= d->limit) return fault(d, BAD_LIMIT); ++d->vm.steps; } while (0)

static NOINLINE ulong F_kernelTrap(Device *d, ulong frame);
static NOINLINE ulong F_fpDispatch(Device *d, ulong role, ulong pc);

static NOINLINE ulong kload(Device *d, ulong a, uint width) {
    return load_mem(&d->vm, d->ram, a, width);
}
static NOINLINE void kstore(Device *d, ulong a, uint width, ulong v) {
    store_mem(&d->vm, d->ram, a, width, v);
}

// This target has neither an interrupt controller nor a hardware TLB.
// Supervisor and user communicate through Frame.form, just like Entry.form.
// Returning to an arbitrary user PC, task switch or stack is not supported.
// The caller resumes at its native call site, never at a guest-supplied PC.
#define TRAP_FRAME (BOOT_ROOT + 9 * 4096 + 262144 - 176)
static NOINLINE ulong trap(Device *d, uint vector, ulong ax, ulong di, ulong si, ulong dx) {
    VM *s = &d->vm;
    if (!s->user || (vector != 14 && vector != 256)) return fault(d, BAD_TRAP);
    uint err = s->pending;
    s->pending = s->user = 0;
    if (vector == 14) ++s->faults;
    else ++s->syscalls;
    for (uint i = 0; i < 176; i += 8) write_phys(d->ram, TRAP_FRAME + i, 8, 0);
    write_phys(d->ram, TRAP_FRAME + 72, 8, di);
    write_phys(d->ram, TRAP_FRAME + 80, 8, si);
    write_phys(d->ram, TRAP_FRAME + 88, 8, dx);
    write_phys(d->ram, TRAP_FRAME + 112, 8, ax);
    write_phys(d->ram, TRAP_FRAME + 120, 8, vector);
    write_phys(d->ram, TRAP_FRAME + 128, 8, err);
    write_phys(d->ram, TRAP_FRAME + 136, 8, U_START);
    write_phys(d->ram, TRAP_FRAME + 144, 8, 35);
    write_phys(d->ram, TRAP_FRAME + 152, 8, 514);
    write_phys(d->ram, TRAP_FRAME + 160, 8, d->sp);
    write_phys(d->ram, TRAP_FRAME + 168, 8, 27);
    F_kernelTrap(d, TRAP_FRAME);
    CHECK();
    if (read_phys(d->ram, TRAP_FRAME + 136, 8) != U_START ||
        read_phys(d->ram, TRAP_FRAME + 144, 8) != 35 ||
        read_phys(d->ram, TRAP_FRAME + 152, 8) != 514 ||
        read_phys(d->ram, TRAP_FRAME + 160, 8) != d->sp ||
        read_phys(d->ram, TRAP_FRAME + 168, 8) != 27) return fault(d, BAD_FRAME);
    s->user = 1;
    if (!s->text_checked) check_text(s, d->ram, d->app);
    return read_phys(d->ram, TRAP_FRAME + 112, 8);
}

// A scalar access crosses at most two pages. Retry only the faulting access
// after the actual Form page-fault handler, never a preceding side effect.
static NOINLINE ulong uload(Device *d, ulong a, uint width) {
    for (uint i = 0; i < 3; ++i) {
        if (!d->vm.user) return fault(d, BAD_TRAP);
        ulong v = load_mem(&d->vm, d->ram, a, width);
        if (d->vm.error || !d->vm.pending) return v;
        trap(d, 14, 0, 0, 0, 0);
        CHECK();
    }
    return fault(d, BAD_ACCESS);
}
static NOINLINE ulong ustore(Device *d, ulong a, uint width, ulong value) {
    for (uint i = 0; i < 3; ++i) {
        if (!d->vm.user) return fault(d, BAD_TRAP);
        store_mem(&d->vm, d->ram, a, width, value);
        if (d->vm.error || !d->vm.pending) return 0;
        trap(d, 14, 0, 0, 0, 0);
        CHECK();
    }
    return fault(d, BAD_ACCESS);
}

static ulong F_fpRawRead(Device *d, ulong p, ulong n) { return trap(d, 256, 0, 0, p, n); }
static ulong F_fpRawWrite(Device *d, ulong p, ulong n) { return trap(d, 256, 1, 1, p, n); }
static NOINLINE ulong F_fpOnStack(Device *d, ulong top, ulong role, ulong pc) {
    // Form locals and return addresses use the GPU's private call stack.
    // Retain the slot's guest stack window for admission and fault accounting.
    if (top <= FP_STACKS || top > FP_STACKS + 8 * 16384 || (top - FP_STACKS) % 16384)
        return fault(d, BAD_FRAME);
    ulong old = d->sp;
    d->sp = top - 16;
    ustore(d, top - 8, 8, old);
    CHECK();
    ulong next = F_fpDispatch(d, role, pc);
    CHECK();
    if (uload(d, top - 8, 8) != old) return fault(d, BAD_FRAME);
    d->sp = old;
    return next;
}

static ulong F_kEnter(Device *d, ulong frame) {
    ulong ip = kload(d, frame + 136, 8), sp = kload(d, frame + 160, 8);
    if (ip != U_START || sp >= (1UL << 47) || kload(d, frame + 144, 8) != 35 ||
        kload(d, frame + 168, 8) != 27 || kload(d, frame + 152, 8) != 514)
        return fault(d, BAD_FRAME);
    d->sp = sp;
    d->entered = 1;
    return 0;
}
static ulong F_kRoot(Device *d) { return d->vm.r[CR3]; }
static ulong F_readFault(Device *d) { return d->vm.r[CR2]; }
static ulong F_kClock(Device *d) { return d->vm.steps; }
static ulong F_kSetFS(Device *d, ulong x) { return d->vm.fs = x; }
static ulong F_kGetFS(Device *d) { return d->vm.fs; }
static ulong F_kSetGS(Device *d, ulong x) { return d->vm.gs = x; }
static ulong F_kGetGS(Device *d) { return d->vm.gs; }
static ulong F_kInvalidate(Device *d, ulong p) { flush_pages(&d->vm); return 0; }
static ulong F_kSwitch(Device *d, ulong root) {
    if ((root & 4095) || root > MEM_BYTES - 4096) return fault(d, BAD_PAGE);
    d->vm.r[CR3] = root;
    flush_pages(&d->vm);
    return 0;
}
static ulong F_kSaveFP(Device *d, ulong p) {
    for (uint i = 0; i < 64 && !d->vm.error; ++i) kstore(d, p + i*8, 8, d->vm.fp[i]);
    return 0;
}
static ulong F_kLoadFP(Device *d, ulong p) {
    for (uint i = 0; i < 64 && !d->vm.error; ++i) d->vm.fp[i] = kload(d, p + i*8, 8);
    return 0;
}
static ulong F_kbdStatus(Device *d) { return 0; }
static ulong F_kbdData(Device *d) { return 0; }
static ulong F_kIdle(Device *d) { return fault(d, BAD_TARGET); }
static ulong F_burstBytes(Device *d, ulong p) { return fault(d, BAD_TARGET); }
static ulong F_wallRead(Device *d, ulong i) {
    if (i >= 16) return fault(d, BAD_PORT);
    return ((global const uchar *)(d->noise + 128))[i];
}
static ulong F_getEntropy(Device *d, ulong p, ulong size) {
    if (size > 1024 || (size + 7) / 8 > 128 - d->vm.rnd) return fault(d, BAD_ENTROPY);
    for (uint i = 0; i < size; i += 8) {
        ulong x = d->noise[d->vm.rnd++];
        for (uint j = 0; j < 8 && i + j < size; ++j) {
            kstore(d, p + i + j, 1, x >> (8 * j));
            CHECK();
        }
    }
    return 1;
}

static ulong F_kHalt(Device *d, ulong status) {
    if (d->vm.stage || d->vm.exit_seen) return fault(d, BAD_REPLY);
    d->vm.status = status & 255;
    d->vm.done = d->vm.exit_seen = 1;
    return 0;
}
static ulong F_putByte(Device *d, ulong byte) {
    if (d->vm.trace >= TRACE_CAP) return fault(d, BAD_SIZE);
    d->logbuf[d->vm.trace++] = (uchar)byte;
    return byte;
}
static NOINLINE ulong F_debugBytes(Device *d, ulong tag, ulong p, ulong n) {
    VM *s = &d->vm;
    if (tag < 1 || tag > 3 || !n || n > 16384 || s->stage) return fault(d, BAD_SIZE);
    s->stage = 3;
    s->left = n;
    s->tag = tag;
    while (n) {
        uint q = physical(s, d->ram, p, 0);
        CHECK();
        uint count = min((uint)n, 4096u - (q & 4095));
        output_chunk(s, d->ram, q, count, d->out, d->cap, d->logbuf);
        CHECK();
        n -= count;
        p += count;
    }
    return 0;
}

// Translate each contiguous fragment before touching any bytes. Charge
// bytes before narrowing lengths. Never round a copy up into the next page.
static NOINLINE ulong transfer(Device *d, ulong dst, ulong src, ulong bytes, uint copy) {
    if (bytes > d->bulk) return fault(d, BAD_LIMIT);
    d->bulk -= (uint)bytes;
    while (bytes) {
        uint p = physical(&d->vm, d->ram, dst, 1);
        CHECK();
        uint q = copy ? physical(&d->vm, d->ram, src, 0) : 0;
        CHECK();
        uint n = min((uint)bytes, 4096u - max(p & 4095, q & 4095));
        uint i = 0;
        if (!copy || p + n <= q || q + n <= p) {
            for (; i + 16 <= n; i += 16) {
                uchar16 block = copy ? vload16(0, d->ram + q + i) : (uchar16)((uchar)src);
                vstore16(block, 0, d->ram + p + i);
            }
        }
        for (; i < n; ++i) d->ram[p+i] = copy ? d->ram[q+i] : (uchar)src;
        dst += n;
        if (copy) src += n;
        bytes -= n;
    }
    return 0;
}
static ulong F_kCopy(Device *d, ulong dst, ulong src, ulong n) { return transfer(d, dst, src, n, 1); }
static ulong F_kFill(Device *d, ulong dst, ulong x, ulong n) { return transfer(d, dst, x, n, 0); }
static ulong F_kPrefix(Device *d, ulong p, ulong n, ulong x) {
    if ((p & 7) || n > d->bulk / 8) return fault(d, BAD_LIMIT);
    d->bulk -= (uint)n * 8;
    for (uint i = 0; i < n; ++i) {
        if (kload(d, p + 8*i, 8) != x) return i;
        CHECK();
    }
    return n;
}
static ulong F_kSetWords(Device *d, ulong p, ulong x, ulong n) {
    if ((p & 7) || n > d->bulk / 8) return fault(d, BAD_LIMIT);
    d->bulk -= (uint)n * 8;
    for (uint i = 0; i < n; ++i) {
        kstore(d, p + 8*i, 8, x);
        CHECK();
    }
    return x;
}
