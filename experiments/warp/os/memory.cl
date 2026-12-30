// Fixed public Form OS appliance. These are *guest* physical addresses.
// No guest value is ever converted to a host pointer or a device pointer.
// One work item owns a VM. Every segment, even a faulting one, stays within
// that VM. No concurrent page-table writer, TLB shootdown or guest DMA.
typedef struct {
    uint op, ip;
    ulong arg;
} Site;
typedef struct {
    uint done, status, error, pc, steps, user, boots, traps;
    uint syscalls, faults, schedule, turns, dispatches, written, trace, slices;
    uint stage, tag, left, exit_seen, rnd, cmos, cf, zf, pending, flags;
    uint page_flags, page_physical;
    ulong page, text_checked, idt, ksp, lstar, efer, fs, gs;
    ulong r[32];
    ulong fp[64];
} VM;
typedef char valid_site_size[sizeof(Site) == 16 ? 1 : -1];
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
#define CODE global const Site *code, global const uint *map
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
static inline void push_word(VMARGS, ulong x) {
    store_mem(s, ram, s->r[SP] - 8, 8, x);
    if (!s->pending && !s->error) s->r[SP] -= 8;
}
static inline void pop_word(VMARGS, uint dst) {
    ulong x = load_mem(s, ram, s->r[SP], 8);
    if (!s->pending && !s->error) {
        s->r[SP] += 8;
        s->r[dst] = x;
    }
}

static inline void jump_to(VM *s, CODE, ulong ip) {
    ulong base = s->user ? U_START : K_START;
    uint length = s->user ? U_BYTES : K_BYTES;
    if (ip < base || ip - base >= length) DIE(BAD_IP);
    uint pc = map[(s->user ? K_BYTES : 0) + (uint)(ip - base)];
    if (pc >= SITE_COUNT || code[pc].ip != ip || (pc >= U_OFFSET) != s->user) DIE(BAD_IP);
    s->pc = pc;
}

static inline void flush_pages(VM *s) {
    s->page_flags = 0;
    s->text_checked = 0;
}

// Return through the actual supervisor exception stub. Only the fixed
// integer guest may fault. Unsupported supervisor exceptions stop the VM.
static NOINLINE void interrupt_vm(VMARGS, CODE, uint vector, uint err, uint ip) {
    if (!s->user || !s->ksp || s->idt > MEM_BYTES - 528 || vector > 32) DIE(BAD_TRAP);
    uint gate = (uint)s->idt + vector * 16;
    uint target = (uint)read_phys(ram, gate, 2) | ((uint)read_phys(ram, gate + 6, 2) << 16);
    if (read_phys(ram, gate + 2, 4) != 0x8e000008UL) DIE(BAD_TRAP);
    s->user = 0;
    s->pending = 0;
    ulong sp = s->r[SP];
    s->r[SP] = s->ksp;
    push_word(s, ram, 27);
    push_word(s, ram, sp);
    push_word(s, ram, 0x202 | s->cf | (s->zf << 6));
    push_word(s, ram, 35);
    push_word(s, ram, ip);
    if (vector == 14) {
        ++s->faults;
        push_word(s, ram, err);
    }
    jump_to(s, code, map, target);
}
