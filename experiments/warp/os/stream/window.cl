// The host sees counters, never a continuation pointer. Only scalar state
// escapes the private call graph. Pointers are rebound at the next command.
enum { OPEN, POST, FINISH, ONESHOT };
enum { NEW, WAITING, CLOSED, REFUSED };
enum { BAD_WINDOW = 18, BAD_RESUME, BAD_SETTLE };
#define MAX_STREAM ((2u << 20) - 4096u - INIT_BYTES)
#define MAX_POSTS 32u
typedef char stream_aligned[STREAM_START % 4 == 0 ? 1 : -1];

typedef struct {
    uint phase, seq, total, pulled, reads, sweeps, bulk, limit;
    ulong sp, failed;
    uint staged, bytes;
} Cursor;
typedef char cursor_size[sizeof(Cursor) == 56 ? 1 : -1];

typedef struct {
    Device d; // first member: the common target always receives &stream.d
    Cursor saved;
    uint operation;
} Stream;

static inline Cursor *state(Device *d) { return &((Stream *)d)->saved; }
static inline uint resuming(Device *d) { return state(d)->phase == WAITING; }

// ClearBlock.form: combine only eight consecutive aligned zero-word visits
// with a single, already cached writable user translation. The first TICK
// has already succeeded. Insufficient credit takes the original loop, so
// a late refusal still occurs at exactly its original instruction frontier.
static inline uint clear_block(Device *d, ulong p, ulong n) {
    VM *s = &d->vm;
    if (n < 64 || (p & 7) || (p & 4095) > 4032 || !s->user || s->pending ||
        (s->page_flags & 7) != 7 || (p & ~4095UL) != s->page || d->limit - s->steps < 7)
        return 0;
    s->steps += 7;
    uint dst = s->page_physical | ((uint)p & 4095);
    vstore8((ulong8)0, 0, (global ulong *)(d->ram + dst));
    return 1;
}

kernel void check_words(global uchar *storage, global uint *errors) {
    uint id = get_global_id(0), test = id % 10, n = id / 10;
    Device d = {0};
    d.ram = storage + id * 4160;
    d.limit = test == 1 ? 7 : 8;
    d.vm.steps = 1;
    d.vm.user = test != 2;
    d.vm.pending = test == 3;
    d.vm.page_flags = test == 4 ? 5 : 7;
    d.vm.page = test == 5 ? 4096 : 0;
    uint p = test == 6 ? 7 : test == 7 ? 4040 : test == 8 ? 4032 : 0;
    uint want = (test == 0 || test >= 8) && n >= 64;
    uint bad = clear_block(&d, p, n) != want || d.vm.steps != 1 + 7 * want;
    for (uint j = 0; j < 4160; ++j)
        bad |= d.ram[j] ^ (want && j >= p && j < p + 64 ? 0 : 0xa5);
    global ulong *w = (global ulong *)d.ram;
    ulong x = ((ulong)id << 32) | (id + 1);
    bad |= direct_words(w, n, x, 1) != x || direct_words(w, n, x, 0) != n;
    if (n) {
        uint at = (test * (n - 1)) / 9;
        w[at] ^= 1;
        bad |= direct_words(w, n, x, 0) != at;
    }
    for (uint j = n * 8; j < 4160; ++j)
        bad |= d.ram[j] ^ (want && j >= p && j < p + 64 ? 0 : 0xa5);
    errors[id] = bad;
}

// At the native read ABI, offer at most the published window, not the
// as-yet-unpopulated tail. fdIO still performs the real buffered read, page
// checks, kCopy and descriptor advance. Only the actual file end may give 0.
static NOINLINE ulong F_fpRawRead(Device *d, ulong p, ulong n) {
    Cursor *c = state(d);
    if (n != 65536 || c->pulled > d->cap || d->cap > c->total) return fault(d, BAD_WINDOW);
    uint take = grant((uint)n, d->cap - c->pulled);
    if (!take && c->pulled != c->total) return fault(d, BAD_WINDOW);
    ulong got = raw_read(d, p, take && ((Stream *)d)->operation == POST ? take : n);
    CHECK();
    if (got != take) return fault(d, BAD_WINDOW);
    c->pulled += take;
    ++c->reads;
    return got;
}

// This is called only at fpSchedule's actual sweep label, BEFORE its TICK.
// A yield cannot charge a turn, settle the roster, or report a guest exit.
static inline uint suspend_sweep(Device *d, ulong failed) {
    Cursor *c = state(d);
    uint op = ((Stream *)d)->operation;
    if ((op == OPEN || op == POST) && c->pulled == d->cap) {
        if (d->vm.written != d->cap || failed > 1) {
            fault(d, BAD_WINDOW);
        } else {
            c->failed = failed;
            d->entered = 2; // unwind the checked chain of direct returns
        }
        return 1;
    }
    ++c->sweeps;
    return 0;
}
