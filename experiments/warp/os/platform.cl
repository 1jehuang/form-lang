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

// One bounded fragment per virtual REP. Split at every guest page boundary.
// Count and pointers remain live in the VM across slices. No assumption that
// consecutive guest pages are consecutive in device RAM.
static NOINLINE void repeat_vm(VMARGS, uint op, global uchar *out, uint cap, global uchar *logbuf) {
    ulong *r = s->r;
    if (!r[CX]) return;
    uint stride = (op == HW_STOSQ || op == HW_SCASQ) ? 8 : 1;
    uint count = r[CX] > 4096 / stride ? 4096 / stride : (uint)r[CX];
    uint p = 0, q = 0;
    if (op != HW_OUTSB) {
        p = physical(s, ram, r[DI], op != HW_SCASQ);
        if (s->error || s->pending) return;
        uint limit = (4096 - (p & 4095)) / stride;
        if (!limit || (stride == 8 && (p & 7))) DIE(BAD_ACCESS);
        if (limit < count) count = limit;
    }
    if (op == HW_MOVSB || op == HW_OUTSB) {
        q = physical(s, ram, r[SI], 0);
        if (s->error || s->pending) return;
        uint limit = 4096 - (q & 4095);
        if (limit < count) count = limit;
    }
    if (op == HW_OUTSB) {
        if (r[DX] != 0xe9) DIE(BAD_PORT);
        output_chunk(s, ram, q, count, out, cap, logbuf);
    } else if (op == HW_SCASQ) {
        for (uint i = 0; i < count; ++i) {
            ulong v = read_phys(ram, p + 8 * i, 8);
            s->cf = r[AX] < v;
            s->zf = r[AX] == v;
            if (!s->zf) {
                count = i + 1;
                break;
            }
        }
    } else {
        uint i = 0, bytes = count * stride;
        ulong fill = stride == 8 ? r[AX] : (r[AX] & 255) * 0x0101010101010101UL;
        if (!((p | q) & 7)) {
            for (; i + 8 <= bytes; i += 8)
                write_phys(ram, p + i, 8, op == HW_MOVSB ? read_phys(ram, q + i, 8) : fill);
        }
        for (; i < bytes; ++i)
            ram[p + i] = op == HW_MOVSB ? ram[q + i] : (uchar)fill;
    }
    if (op != HW_OUTSB) r[DI] += count * stride;
    if (op == HW_OUTSB || op == HW_MOVSB) r[SI] += count;
    r[CX] -= count;
    if (r[CX] && (op != HW_SCASQ || s->zf)) --s->pc;
}

static NOINLINE void hardware(VMARGS, CODE, VMIO, Site t) {
    ulong *r = s->r;
    uint op = t.op & 255, off = (uint)t.arg;
    if (s->user && op > HW_POP && op != HW_CALLSYS) DIE(BAD_OP);
    if (op >= HW_MOVSB && op <= HW_OUTSB) {
        repeat_vm(s, ram, op, out, cap, logbuf);
        return;
    }
    switch (op) {
    case HW_NOP: return;
    case HW_STOP: DIE(BAD_HALT);
    case HW_STC: s->cf = 1; return;
    case HW_CLC: s->cf = 0; return;
    case HW_LOOP:
        if (--r[CX]) s->pc = off;
        return;
    case HW_ZEXT: r[AX] = r[DI] & 255; return;
    case HW_IDT:
        if (off > MEM_BYTES - 10 || read_phys(ram, off, 2) != 527) DIE(BAD_TRAP);
        s->idt = read_phys(ram, off + 2, 8);
        return;
    case HW_TSS:
        if (r[AX] != 40) DIE(BAD_TRAP);
        // Exact bootTSS, aligned from the published bootGDT segment.
        s->ksp = read_phys(ram, RW_START + 4096 + 4, 8);
        return;
    case HW_CALLSYS:
        if (!s->user || s->pc >= SITE_COUNT) DIE(BAD_TRAP);
        r[CX] = code[s->pc].ip;
        r[11] = 0x202 | s->cf | (s->zf << 6);
        s->user = 0;
        ++s->syscalls;
        jump_to(s, code, map, s->lstar);
        return;
    case HW_SYSRET:
        s->user = 1;
        s->cf = r[11] & 1;
        s->zf = (r[11] >> 6) & 1;
        jump_to(s, code, map, r[CX]);
        return;
    case HW_IRET: {
        ulong ip = load_mem(s, ram, r[SP], 8), cs = load_mem(s, ram, r[SP] + 8, 8);
        ulong flags = load_mem(s, ram, r[SP] + 16, 8), sp = load_mem(s, ram, r[SP] + 24, 8);
        ulong ss = load_mem(s, ram, r[SP] + 32, 8);
        if (cs != 35 || ss != 27 || (flags & 0x202) != 0x202) DIE(BAD_FRAME);
        r[SP] = sp;
        s->cf = flags & 1;
        s->zf = (flags >> 6) & 1;
        s->user = 1;
        jump_to(s, code, map, ip);
        return;
    }
    case HW_CPU:
        if (r[AX] != 1) DIE(BAD_OP);
        r[AX] = r[BX] = r[DX] = 0;
        r[CX] = 0x40000000UL;
        return;
    case HW_RAND:
        if (s->rnd >= 128) DIE(BAD_ENTROPY);
        r[AX] = noise[s->rnd++];
        s->cf = 1;
        s->zf = 0;
        return;
    case HW_INVL: flush_pages(s); return;
    case HW_SAVE:
    case HW_RESTORE:
        for (uint i = 0; i < 64 && !s->error; ++i) {
            if (op == HW_SAVE)
                store_mem(s, ram, r[DI] + 8 * i, 8, s->fp[i]);
            else
                s->fp[i] = load_mem(s, ram, r[DI] + 8 * i, 8);
        }
        return;
    case HW_WRM: {
        ulong v = (r[DX] << 32) | (uint)r[AX];
        switch ((uint)r[CX]) {
        case 0xc0000080u: s->efer = v; break;
        case 0xc0000081u:
        case 0xc0000084u: break; // Fixed STAR and FMASK.
        case 0xc0000082u: s->lstar = v; break;
        case 0xc0000100u: s->fs = v; break;
        case 0xc0000101u: s->gs = v; break;
        default: DIE(BAD_MSR);
        }
        return;
    }
    case HW_CLOCK:
    case HW_RDM: {
        ulong v = s->steps;
        if (op != HW_CLOCK) {
            switch ((uint)r[CX]) {
            case 0xc0000080u: v = s->efer; break;
            case 0xc0000100u: v = s->fs; break;
            case 0xc0000101u: v = s->gs; break;
            default: DIE(BAD_MSR);
            }
        }
        r[AX] = (uint)v;
        r[DX] = v >> 32;
        return;
    }
    case HW_WRITE:
        switch (off) {
        case 0xe9: output_byte(s, out, cap, logbuf, (uint)r[AX]); return;
        case 0xf4:
            if (!s->exit_seen || s->stage || r[AX] != 1 + (s->status > 126 ? 126 : s->status))
                DIE(BAD_REPLY);
            s->done = 1;
            return;
        case 0x70: s->cmos = r[AX] & 127; return;
        case 0x20:
        case 0x21:
        case 0xa0:
        case 0xa1:
        case 0x43:
        case 0x40: return;
        default: DIE(BAD_PORT);
        }
    case HW_READ: {
        uint v = 0;
        if (off == 0x71 && s->cmos < 16)
            v = ((global const uchar *)(noise + 128))[s->cmos];
        else if (off != 0x64 && off != 0x60)
            DIE(BAD_PORT);
        r[AX] = (r[AX] & ~255UL) | v;
        return;
    }
    }
    uint dst = (t.op >> 8) & 31, src = (t.op >> 13) & 31, n = (t.op >> 18) & 15, m = t.op >> 22;
    ulong mask = ~0UL >> (64 - 8 * n);
    ulong addr = r[dst] + off, x = r[dst], y = r[src];
    if (m & 4) y = (ulong)(long)(int)(t.arg >> 32);
    if (m & 2) y = op == HW_LEA ? y + off : load_mem(s, ram, y + off, n);
    if ((m & 1) && op != HW_MOV) x = load_mem(s, ram, addr, n);
    if (s->pending || s->error) return;
    x &= mask;
    y &= mask;
    ulong result = y;
    switch (op) {
    case HW_POP: pop_word(s, ram, dst); return;
    case HW_PUSH: push_word(s, ram, y); return;
    case HW_MOV:
    case HW_LEA: break;
    case HW_CMOVA:
        if (s->cf || s->zf) return;
        break;
    case HW_CMP:
        s->cf = x < y;
        s->zf = x == y;
        return;
    case HW_TEST:
        s->cf = 0;
        s->zf = !(x & y);
        return;
    case HW_BAND: result = x & y; break;
    case HW_BOR: result = x | y; break;
    case HW_BXOR: result = x ^ y; break;
    case HW_SHL: result = x << (y & 63); break;
    case HW_SHR: result = x >> (y & 63); break;
    case HW_MINUS: result = x - y; break;
    case HW_PLUS: result = x + y; break;
    case HW_INC: result = x + 1; break;
    case HW_DEC: result = x - 1; break;
    default: DIE(BAD_OP);
    }
    result &= mask;
    if (op != HW_MOV && op != HW_LEA && op != HW_CMOVA) {
        s->zf = result == 0;
        if (op != HW_INC && op != HW_DEC)
            s->cf = op == HW_MINUS ? x < y : op == HW_PLUS && result < x;
    }
    if (m & 1)
        store_mem(s, ram, addr, n, result);
    else {
        if (dst == CR3) flush_pages(s);
        r[dst] = n < 4 ? (r[dst] & ~mask) | result : result;
    }
}
