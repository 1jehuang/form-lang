// One active work-item per stream. Only dispatch boundaries synchronize
// with the host. Dispatches do not wait for a CPU writer or another group.
static void resume(Stream *stream) {
    Device *d = &stream->d;
    ulong result = F_fpSchedule(d);
    if (d->vm.error || d->entered == 2) return;
    if (d->entered || d->vm.done || stream->operation != FINISH) {
        fault(d, BAD_SETTLE);
        return;
    }
    // The checked FIP caller chain returns exactly `result` to the exit ABI.
    trap(d, 256, 60, result, 0, 0);
}

kernel void serve(global uchar *machines, global uchar *cursors, RAM, VMIO,
                  global const uchar *app, uint total, uint op, uint seq, uint limit) {
    // Fixed strides, independent of the untrusted window length or cursor.
    size_t slot = get_global_id(0);
    if (slot >= 4) return;
    global VM *vm = (global VM *)(machines + slot * 1024);
    global Cursor *cursor = (global Cursor *)(cursors + slot * 1024);
    ram += slot * MEM_BYTES;
    noise += slot * 130;
    logbuf += slot * TRACE_CAP;
    out += slot * (2u << 20);
    Stream stream = {0};
    Device *d = &stream.d;
    Cursor *c = &stream.saved;
    VM *s = &d->vm;
    uint first = op == OPEN || op == ONESHOT;
    uint yield = op == OPEN || op == POST;
    if (total > MAX_STREAM || cap > total || !limit || limit > 2097152 || op > ONESHOT)
        goto reject;
    if (first) {
        if (cursor->phase != NEW || seq || cap != (op == OPEN ? 0u : total)) goto reject;
        c->total = total;
        c->limit = limit;
        c->bulk = MEM_BYTES;
    } else {
        *s = *vm;
        *c = *cursor;
        if (c->phase != WAITING || c->seq != seq || c->total != total || c->limit != limit ||
            c->pulled != s->written || !s->user || s->boots != 1 || s->schedule != 1 ||
            s->done || s->exit_seen || s->error || s->pending || s->stage || s->flags ||
            c->failed > 1 || c->bulk > MEM_BYTES || s->steps > limit) goto reject;
        if (op == POST) {
            if (seq >= MAX_POSTS || cap <= c->pulled || cap - c->pulled > 1024u * 1036u)
                goto reject;
            ++c->seq;
        } else if (c->pulled != total || cap != total ||
                   (c->staged && (c->staged != seq || c->bytes != total))) goto reject;
    }
    stream.operation = op;
    d->ram = ram;
    d->noise = noise;
    d->out = out;
    d->cap = cap;
    d->logbuf = logbuf;
    d->app = app;
    d->limit = limit;
    d->bulk = c->bulk;
    d->sp = c->sp;
    ++s->slices;
    if (first) start_form(d);
    else resume(&stream);
    c->bulk = d->bulk;
    c->sp = d->sp;
    if (!s->error && (s->pending || s->stage || c->pulled != cap || s->written != cap ||
                      s->boots != 1 || s->schedule != 1 || s->turns != s->dispatches ||
                      (yield ? (d->entered != 2 || !s->user || s->done || s->exit_seen)
                             : (d->entered || !s->done || !s->exit_seen || s->status || c->failed))))
        s->error = BAD_SETTLE;
    c->phase = s->error ? REFUSED : yield ? WAITING : CLOSED;
    *vm = *s;
    *cursor = *c;
    return;
reject:
    // A protocol violation is terminal, even if an older VM had already exited.
    vm->flags = 0;
    vm->error = BAD_RESUME;
    cursor->phase = REFUSED;
}

// A provisional compilation is not a successful exit. Cross-check the
// *current* output against both the module and an independent upload. The
// compiler only sees bytes from the FIP sink. No candidate is read back
// until the real EOF, exit, original whole-stream admit and per-batch retire.
kernel void stage_window(global VM *vm, global Cursor *c, global const uchar *ram,
                         global const uchar *out, global const uchar *input,
                         global uchar *requests, uint begin, uint seq, uint jobs) {
    local uint bad;
    uint lane = get_local_id(0), lanes = get_local_size(0);
    uint n = jobs * 1036u;
    if (!lane) {
        uint2 gap = handoff(begin + n, vm->written);
        bad = c->phase != WAITING || c->failed || c->seq != seq || c->staged + 1 != seq ||
              c->bytes != begin || c->pulled != vm->written || vm->boots != 1 ||
              vm->schedule != 1 || !c->reads || vm->turns != c->reads * 3 ||
              vm->dispatches != vm->turns || vm->error || vm->pending || vm->flags ||
              vm->stage || vm->exit_seen || vm->done || gap.x || gap.y ||
              !jobs || jobs > 1024 || begin % 1036 || begin > MAX_STREAM || n > MAX_STREAM - begin;
    }
    barrier(CLK_LOCAL_MEM_FENCE);
    uint diff = 0;
    if (jobs && jobs <= 1024 && !(begin % 1036) && begin <= MAX_STREAM && n <= MAX_STREAM - begin) {
        for (uint i = lane; i < n / 4; i += lanes) {
            uint b = ((global const uint *)(out + begin))[i];
            diff |= (b ^ ((global const uint *)(ram + STREAM_START + begin))[i]) |
                    (b ^ ((global const uint *)input)[i]);
            ((global uint *)requests)[i] = b;
        }
    }
    if (diff) atomic_or(&bad, 1u);
    barrier(CLK_LOCAL_MEM_FENCE | CLK_GLOBAL_MEM_FENCE);
    if (bad) {
        for (uint i = lane; i < jobs && i < 1024; i += lanes)
            ((global uint *)requests)[i * 259] = 0;
        if (!lane) {
            if (!vm->error) vm->error = BAD_WINDOW;
            c->phase = REFUSED;
        }
    } else if (!lane) {
        c->bytes += n;
        ++c->staged;
    }
}
