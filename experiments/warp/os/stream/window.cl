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

// fpClear still executes every Form loop header, branch and store. A hit
// in the same VM's writable user translation cannot fault or cross a page.
static inline void clear_word(Device *d, ulong p) {
    VM *s = &d->vm;
    if (s->user && !(p & 7) && !s->pending && (s->page_flags & 7) == 7 &&
        (p & ~4095UL) == s->page) {
        write_phys(d->ram, s->page_physical | ((uint)p & 4095), 8, 0);
    } else {
        ustore(d, p, 8, 0);
    }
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
