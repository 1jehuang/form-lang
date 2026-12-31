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

// A bounded instruction interpreter over the linked Form work model. The
// entire immutable supervisor and the one admitted FIP are present, not
// only branches observed on a reference boot. Only the OS can invoke the
// device ports. Neither a Rust request nor an emitted object is executed.
static inline void execute(VMARGS, CODE, VMIO, global const uchar *app, uint limit) {
    ulong *r = s->r;
    if (!s->steps) {
        r[AX] = 0x2badb002;
        r[BX] = MBI;
        s->fp[0] = 0x37f;
        s->fp[3] = 0x1f80;
    }
    ++s->slices;
    for (uint k = 0; k < limit && !s->error && !s->done; ++k) {
        // Only the clean-boot benchmark supplies a zero output capacity.
        // Stop before fpSchedule, not after any turn or input syscall.
        if (!cap && s->pc == FPSCHEDULE) return;
        uint pc = s->pc;
        if (pc >= SITE_COUNT || (pc >= U_OFFSET) != s->user) DIE(BAD_IP);
        Site t = code[pc];
        if (s->user && !s->text_checked) {
            check_text(s, ram, app);
            if (s->error) return;
        }
        ++s->steps;
        if (pc == KERNELSTART) ++s->boots;
        if (pc == KERNELTRAP) ++s->traps;
        if (pc == FPSCHEDULE) ++s->schedule;
        if (pc == FPTURN) ++s->turns;
        if (pc == FPDISPATCH) ++s->dispatches;
        s->pc = pc + 1;
        uint op = t.op & 255;
        ulong a = t.arg;
        // Model codes S..j: load argument, immediate, spill argument, for
        // each of the six SysV integer argument registers in that order.
        if (op >= 'S' && op <= 'j') {
            uint selector = op >= 'a' ? op - 'a' + 8 : op - 'S';
            uint group = selector / 3, mode = selector % 3;
            uint reg = group == 0   ? DI
                       : group == 1 ? SI
                       : group == 2 ? DX
                       : group == 3 ? CX
                                    : group + 4;
            if (mode == 2)
                store_mem(s, ram, r[BP] - a, 8, r[reg]);
            else {
                ulong value = mode ? a : load_mem(s, ram, r[BP] - a, 8);
                if (!s->pending) r[reg] = value;
            }
        } else
            switch (op) {
            case 'x': push_word(s, ram, r[BP]); break;
            case 'Q': r[BP] = r[SP]; break;
            case 'z': r[SP] -= a; break;
            case 'k': {
                ulong v = load_mem(s, ram, r[BP] - a, 8);
                if (!s->pending) r[AX] = v;
                break;
            }
            case 'l':
            case 'P': r[AX] = a; break;
            case 'm': store_mem(s, ram, r[BP] - a, 8, r[AX]); break;
            case 'n':
            case 'o':
            case 'p':
            case 'q': {
                ulong v = load_mem(s, ram, r[AX] + a, 1u << (op - 'n'));
                if (!s->pending) r[AX] = v;
                break;
            }
            case 'r':
            case 's':
            case 't':
            case 'u': store_mem(s, ram, r[AX] + a, 1u << (op - 'r'), r[CX]); break;
            case '0':
                s->cf = r[AX] < r[CX];
                r[AX] -= r[CX];
                break;
            case '1': r[AX] <<= r[CX] & 63; break;
            case '2': r[AX] >>= r[CX] & 63; break;
            case '3': r[AX] ^= r[CX]; break;
            case '4': r[DX] = 0; break;
            case 'A': r[AX] += r[CX]; break;
            case 'B': r[AX] &= r[CX]; break;
            case 'w': r[AX] |= r[CX]; break;
            case 'G': r[AX] *= r[CX]; break;
            case 'F':
                if (!r[CX] || r[DX]) DIE(BAD_DIV);
                r[DX] = r[AX] % r[CX];
                r[AX] /= r[CX];
                break;
            case 'R': r[AX] = r[DX]; break;
            case 'D':
                s->cf = r[AX] < r[CX];
                s->zf = r[AX] == r[CX];
                break;
            case 'E':
                if (s->cf) r[AX] = r[DX];
                break;
            case 'H': s->pc = (uint)a; break;
            case 'I':
                if (s->zf) s->pc = (uint)a;
                break;
            case 'J':
                if (!s->zf) s->pc = (uint)a;
                break;
            case 'K':
                if (s->cf) s->pc = (uint)a;
                break;
            case 'L':
                if (!(s->cf | s->zf)) s->pc = (uint)a;
                break;
            case 'M':
                if (s->cf | s->zf) s->pc = (uint)a;
                break;
            case 'N':
                if (!s->cf) s->pc = (uint)a;
                break;
            case 'C':
                if (pc + 1 >= SITE_COUNT) DIE(BAD_IP);
                push_word(s, ram, code[pc + 1].ip);
                s->pc = (uint)a;
                break;
            case 'O': {
                ulong bp = load_mem(s, ram, r[BP], 8);
                if (!s->pending) {
                    r[SP] = r[BP] + 8;
                    r[BP] = bp;
                }
                break;
            }
            case 'y': {
                ulong ip = load_mem(s, ram, r[SP], 8);
                if (!s->pending && !s->error) {
                    r[SP] += 8;
                    jump_to(s, code, map, ip);
                }
                break;
            }
            default: hardware(s, ram, code, map, noise, out, cap, logbuf, t); break;
            }
        if (s->error) {
            s->pc = pc;
            break;
        }
        if (s->pending) interrupt_vm(s, ram, code, map, 14, s->pending, t.ip);
    }
}

// The queue contains a fixed worst-case budget of slices. Completed VMs
// become inert. No readback, host decision, polling or grid spin barrier.
kernel void boot(global uchar *records, RAM, CODE, VMIO, global const uchar *app, uint limit) {
    // The launcher bounds the NDRange and reserves a complete stride per VM.
    // A stopped peer never participates in another peer's control flow.
    size_t slot = get_global_id(0);
    global VM *vm = (global VM *)(records + slot * 1024);
    ram += slot * MEM_BYTES;
    noise += slot * 130;
    out += slot * (cap + 64);
    logbuf += slot * TRACE_CAP;
    if (vm->done || vm->error || (!cap && vm->pc == FPSCHEDULE)) return;
    VM state = *vm;
    execute(&state, ram, code, map, noise, out, cap, logbuf, app, limit);
    *vm = state;
}
