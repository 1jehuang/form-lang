// Fixed public Form OS appliance. These are *guest* physical addresses.
// No guest value is ever converted to a host pointer or a device pointer.
// One work item owns a VM. Every segment, even a faulting one, stays within
// that VM. No concurrent page-table writer, TLB shootdown or guest DMA.
typedef struct {
    uint done, status, error, pc, steps, user, boots, traps;
    uint syscalls, faults, schedule, turns, dispatches, written, trace, slices;
    uint stage, tag, left, exit_seen, rnd, cmos, cf, zf, pending, flags;
    uint page_flags, page_physical;
    ulong page, text_checked, idt, ksp, lstar, efer, fs, gs;
    ulong r[32];
    ulong fp[64];
} VM;
typedef char valid_vm_size[sizeof(VM) <= 1024 ? 1 : -1];

enum { AX, CX, DX, BX, SP, BP, SI, DI, CR0 = 16, CR2 = 18, CR3 = 19, CR4 = 20 };
enum {
    BAD_IP = 1,
    BAD_PAGE,
    BAD_ACCESS,
    BAD_OP,
    BAD_TRAP,
    BAD_PORT,
    BAD_SIZE,
    BAD_FRAME,
    BAD_ENTROPY,
    BAD_MSR,
    BAD_HALT,
    BAD_REPLY,
    BAD_IMAGE,
    BAD_DIV
};
#define HIGH 0xffff800000000000UL
#define PG_MASK 0x000ffffffffff000UL
#define TRACE_CAP 1024u
#define NOINLINE __attribute__((noinline))
#define DIE(e)                                                                                     \
    do {                                                                                           \
        s->error = (e);                                                                            \
        return;                                                                                    \
    } while (0)
#define RAM global uchar *ram
#define VMARGS VM *s, RAM
#define VMIO global const ulong *noise, global uchar *out, uint cap, global uchar *logbuf

static inline ulong read_phys(global const uchar *ram, uint p, uint n) {
    if (n == 8 && !(p & 7)) return *(global const ulong *)(ram + p);
    ulong v = 0;
    for (uint i = 0; i < n; ++i)
        v |= (ulong)ram[p + i] << (8 * i);
    return v;
}
static inline void write_phys(RAM, uint p, uint n, ulong x) {
    if (n == 8 && !(p & 7))
        *(global ulong *)(ram + p) = x;
    else
        for (uint i = 0; i < n; ++i)
            ram[p + i] = (uchar)(x >> (8 * i));
}

// The linked bootstrap identity and high direct maps have fixed physical
// ranges. All user pages (including supervisor copies) use the real CR3.
// A missed user reservation becomes vector 14 in the guest's own IDT.
static NOINLINE uint walk(VMARGS, ulong va, uint write, uint fetch) {
    ulong page = va & ~4095UL;
    ulong base = s->r[CR3] & PG_MASK;
    uint want = 1 | (write << 1) | (s->user << 2);
    uint allow = 7;
    if (va >= (1UL << 47)) {
        s->error = BAD_ACCESS;
        return 0;
    }
    for (int shift = 39; shift >= 12; shift -= 9) {
        if (base > MEM_BYTES - 4096) {
            s->error = BAD_PAGE;
            return 0;
        }
        uint at = (uint)base + ((uint)(va >> shift) & 511) * 8;
        ulong pte = read_phys(ram, at, 8);
        allow &= (uint)pte;
        if ((allow & want) != want || (fetch && (pte >> 63))) {
            s->r[CR2] = va;
            if (!s->user)
                s->error = BAD_ACCESS;
            else
                s->pending = (allow & 1) | (write << 1) | 4 | (fetch << 4);
            return 0;
        }
        if (shift != 12 && (pte & 128)) {
            s->error = BAD_PAGE;
            return 0;
        }
        base = pte & PG_MASK;
    }
    if (base > MEM_BYTES - 4096) {
        s->error = BAD_PAGE;
        return 0;
    }
    s->page = page;
    s->page_physical = (uint)base;
    s->page_flags = allow;
    return (uint)base | (uint)(va & 4095);
}

static inline uint physical(VMARGS, ulong va, uint write) {
    if (!s->user && (va < 0x400000UL || (va >= HIGH && va - HIGH < MEM_BYTES))) {
        uint p = (uint)va;
        // After paging is enabled the first writable guest byte is __fk_rw.
        if (write && (s->r[CR0] & 0x80000000UL) && p < RW_START) s->error = BAD_ACCESS;
        return p;
    }
    uint need = 1 | (write << 1) | (s->user << 2);
    if ((va & ~4095UL) == s->page && (s->page_flags & need) == need)
        return s->page_physical | ((uint)va & 4095);
    return walk(s, ram, va, write, 0);
}

static inline ulong load_mem(VMARGS, ulong va, uint n) {
    uint p = physical(s, ram, va, 0);
    if (s->pending || s->error) return 0;
    uint room = 4096 - (p & 4095);
    if (n <= room) return read_phys(ram, p, n);
    uint q = physical(s, ram, va + room, 0);
    if (s->pending || s->error) return 0;
    return read_phys(ram, p, room) | (read_phys(ram, q, n - room) << (8 * room));
}
static inline void store_mem(VMARGS, ulong va, uint n, ulong x) {
    uint p = physical(s, ram, va, 1);
    if (s->pending || s->error) return;
    uint room = 4096 - (p & 4095);
    if (n <= room) {
        write_phys(ram, p, n, x);
        return;
    }
    // Translate both pages before changing the first. A retry is exact.
    uint q = physical(s, ram, va + room, 1);
    if (s->pending || s->error) return;
    write_phys(ram, p, room, x);
    write_phys(ram, q, n - room, x >> (8 * room));
}
static inline void flush_pages(VM *s) {
    s->page_flags = 0;
    s->text_checked = 0;
}

// This fixed profile has one eagerly loaded, immutable executable. At user
// entry and after every translation flush, require the *actual* CR3 mappings
// to match its checked RX segment. This includes instructions split by a page.
static NOINLINE void check_text(VMARGS, global const uchar *app) {
    for (uint offset = 0; offset < U_BYTES; offset += 4096) {
        uint p = walk(s, ram, U_START + offset, 0, 1);
        if (s->error || s->pending || (s->page_flags & 2)) DIE(BAD_IMAGE);
        uint n = min(4096u, U_BYTES - offset);
        for (uint i = 0; i < n; i += 8) {
            uint size = min(8u, n - i);
            if (read_phys(ram, p + i, size) != read_phys(app, 4096 + offset + i, size))
                DIE(BAD_IMAGE);
        }
    }
    s->text_checked = 1;
}

// Entry.form's virtual platform: no host callbacks, clock polling, arbitrary
// ports or device addresses. Entropy is a finite independent boot input.
static inline void output_byte(VM *s, global uchar *out, uint cap, global uchar *logbuf,
                               uint byte) {
    byte &= 255;
    if (s->exit_seen) DIE(BAD_REPLY);
    switch (s->stage) {
    case 0:
        if (byte < 1 || byte > 4) DIE(BAD_PORT);
        s->tag = byte;
        s->stage = 1;
        return;
    case 1:
        s->left = byte;
        s->stage = 2;
        return;
    case 2:
        s->left |= byte << 8;
        if (!s->left || s->left > 16384 || (s->tag == 4 && s->left != 1)) DIE(BAD_SIZE);
        s->stage = 3;
        return;
    case 3:
        if (s->tag == 1) {
            if (s->written >= cap) DIE(BAD_SIZE);
            out[s->written++] = (uchar)byte;
        } else if (s->tag == 4) {
            s->status = byte;
            s->exit_seen = 1;
        } else {
            if (s->trace >= TRACE_CAP) DIE(BAD_SIZE);
            logbuf[s->trace++] = (uchar)byte;
        }
        if (!--s->left) s->stage = 0;
        return;
    default: DIE(BAD_PORT);
    }
}

// One translated page inside one stdout frame. No header, trace, status
// or possible partial write takes this fast path. Handoff.form returns the
// excess and remaining lengths from the same pair of checked instructions.
static inline void output_chunk(VM *s, global const uchar *ram, uint q, uint count,
                                global uchar *out, uint cap, global uchar *logbuf) {
    uint2 gap = handoff(count, s->left);
    if (!s->exit_seen && s->tag == 1 && s->stage == 3 && !gap.x && s->written <= cap &&
        count <= cap - s->written) {
        uint dst = s->written, i = 0;
        // cap + 64 is the stride for concurrent guests. The source and
        // destination are disjoint buffers. Never round either span up.
        if (!((q | dst | cap) & 7)) {
            for (; i + 8 <= count; i += 8)
                write_phys(out, dst + i, 8, read_phys(ram, q + i, 8));
        }
        for (; i < count; ++i)
            out[dst + i] = ram[q + i];
        s->written += count;
        s->left = gap.y;
        if (!s->left) s->stage = 0;
    } else {
        for (uint i = 0; i < count && !s->error; ++i)
            output_byte(s, out, cap, logbuf, ram[q + i]);
    }
}
