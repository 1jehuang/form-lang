// Serial gate regression. Only the fixture selects the active record.
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t W;
enum { PAGE = 65536 };
typedef struct {
    W id, alive, pc, fuel, fault, retries, io, edges;
    W page, len, token, serial, queue, bytes, from, sender;
    W role, limit, boots, ticks, sent, wait, weight, reserved[9], cells[32];
} Record;
_Static_assert(sizeof(Record) == 512, "record ABI");
extern Record fpContexts[8], *fpActive;
extern unsigned char fpBuffers[16 * PAGE];
extern W fk_6_fpSpawn(W,W,W,W,W,W), fk_2_fpRetire(Record *,W);
extern W fk_2_fpFault(Record *,W), fk_1_fipNew(W), fk_1_fipDrop(W);
extern W fk_0_fipHeld(void), fk_0_fipSelf(void), fk_0_fipSender(void);
extern W fk_2_fipSend(W,W), fk_0_fipTake(void), fk_1_fipLength(W);
extern W fk_2_fipPeek(W,W), fk_3_fipPoke(W,W,W);
extern W fk_1_fipGet(W), fk_2_fipSet(W,W);

static Record *activate(W id) {
    fpActive = &fpContexts[id - 1];
    assert(fk_0_fipSelf() == id);
    return fpActive;
}

// Every physical page occurs exactly once, including unused spares.
static void permutation(void) {
    unsigned seen = 0;
    for (int i = 0; i < 8; ++i) {
        Record *r = &fpContexts[i];
        for (int j = 0; j < 2; ++j) {
            W off = (j ? r->queue : r->page) - (W)fpBuffers;
            assert(off < sizeof fpBuffers && off % PAGE == 0);
            seen |= 1u << (off / PAGE);
        }
    }
    assert(seen == 0xffff);
}

// Fork negative cases from the same fixture, not a runtime recovery path.
#define DENIED(expr, reason) do { \
    Record before[8]; \
    memcpy(before, fpContexts, sizeof before); \
    assert((expr) == 0 && fpActive->fault == (reason)); \
    assert(!fk_0_fipSelf() && !fk_2_fipSet(0, 123)); \
    assert(!fk_2_fpFault(fpActive, 99) && fpActive->fault == (reason)); \
    fpActive->fault = 0; \
    assert(!memcmp(before, fpContexts, sizeof before)); \
} while (0)

static void transfer(void) {
    Record *a = activate(1), *b = &fpContexts[1];
    W page = a->page, spare = b->queue, old = b->page;
    assert(!fk_0_fipTake() && !a->fault);
    assert(fk_2_fipSet(31, UINT64_MAX) && fk_1_fipGet(31) == UINT64_MAX);
    DENIED(fk_2_fipSet(32, 1), 5);
    DENIED(fk_1_fipGet(UINT64_MAX), 5);
    DENIED(fk_1_fipNew(PAGE + 1), 9);
    W t = fk_1_fipNew(PAGE);
    assert(t == 17 && fk_3_fipPoke(t, PAGE - 1, 255));
    DENIED(fk_3_fipPoke(t, PAGE, 9), 4);
    DENIED(fk_2_fipPeek(t, UINT64_MAX), 4);
    DENIED(fk_2_fipSend(t, 1), 6);
    DENIED(fk_2_fipSend(t, 3), 6);
    DENIED(fk_2_fipSend(t, 0), 6);
    DENIED(fk_2_fipSend(t, 9), 6);
    DENIED(fk_2_fipSend(t + 16, 2), 6);
    assert(fk_2_fipSend(t, 2) == 1);
    assert(a->page == spare && !a->token && !a->len && a->sent == 1);
    assert(b->queue == page && b->from == 1 && b->bytes == PAGE);
    permutation();
    DENIED(fk_1_fipDrop(t), 8);
    W next = fk_1_fipNew(0);
    assert(next == 33 && !fk_1_fipLength(next) && !a->fault);
    DENIED(fk_2_fipPeek(next, 0), 4);
    Record src = *a, dst = *b;
    assert(!fk_2_fipSend(next, 2));
    assert(!memcmp(a, &src, sizeof src) && !memcmp(b, &dst, sizeof dst));
    activate(2);
    assert(!fk_1_fipGet(31));
    W u = fk_0_fipTake();
    assert(u == 18 && fk_0_fipSender() == 1 && fk_1_fipLength(u) == PAGE);
    assert(b->page == page && b->queue == old && !b->from && !b->bytes);
    assert(fk_2_fipPeek(u, PAGE - 1) == 255);
    DENIED(fk_3_fipPoke(t, 0, 7), 4);
    DENIED(fk_0_fipTake(), 7);
    assert(fk_1_fipDrop(u) && !b->sender && !b->token && !b->len);
    W fresh = fk_1_fipNew(PAGE);
    assert(fresh == 34 && b->page == page);
    for (unsigned i = 0; i < PAGE; ++i) assert(!((unsigned char *)page)[i]);
    DENIED(fk_1_fipDrop(u), 8);
    assert(fk_1_fipDrop(fresh));
    activate(1);
    assert(fk_2_fipSend(next, 2));
    activate(2);
    u = fk_0_fipTake();
    assert(u == 50 && !fk_1_fipLength(u) && fk_0_fipSender() == 1);
    assert(fk_1_fipDrop(u));
}

static void cycle(void) {
    uint32_t seed = 42;
    for (int i = 0; i < 4096; ++i) {
        seed = seed * 1664525u + 1013904223u;
        W src = 1 + (seed >> 29), dst = 1 + ((seed >> 16) & 7);
        if (src == dst || (src == 1 && dst == 3)) continue;
        Record *a = activate(src);
        W page = a->page, t = fk_1_fipNew(1);
        assert(t && fk_3_fipPoke(t, 0, seed & 255));
        assert(fk_2_fipSend(t, dst) && !fk_0_fipHeld());
        permutation();
        Record *b = activate(dst);
        assert(b->queue == page);
        W u = fk_0_fipTake();
        assert(u && b->page == page && fk_0_fipSender() == src);
        assert(fk_2_fipPeek(u, 0) == (seed & 255) && fk_1_fipDrop(u));
        permutation();
    }
}

static void lifetime(void) {
    Record *b = activate(8);
    b->serial = UINT64_C(0xffffffffffffffe8);
    W t = fk_1_fipNew(1);
    assert(t == UINT64_MAX - 7 && fk_1_fipDrop(t));
    DENIED(fk_1_fipNew(1), 9);
    for (W i = 0; i < 32; ++i) assert(fk_2_fipSet(i, i + 1));
    activate(1);
    assert(fk_2_fipSend(fk_1_fipNew(5), 8));
    activate(8);
    DENIED(fk_0_fipTake(), 7);
    W page = b->page, queue = b->queue;
    assert(!fk_2_fpRetire(b, 0) && !fk_0_fipSelf());
    assert(!b->alive && !b->from && !b->bytes && b->serial == t);
    assert(page == b->page && queue == b->queue);
    for (int i = 0; i < 32; ++i) assert(!b->cells[i]);
    assert(!fk_6_fpSpawn(8, 1, 255, 0, 100, 0));
    activate(1);
    t = fk_1_fipNew(1);
    DENIED(fk_2_fipSend(t, 8), 6);
    assert(fk_1_fipDrop(t));
    permutation();
}

extern W fk_2_fipTrim(W,W), fk_0_fipRecv(void), fk_2_fipPost(W,W), fk_0_fipReject(void);
extern W fk_1_fpReady(Record *), fk_1_fpSlice(Record *), fk_1_fpSettle(W);
extern unsigned char fpStacks[8][16384];

static void waits(void) {
    Record *b = activate(7);
    assert(!fk_0_fipRecv() && b->wait == 9 && !b->fault);
    Record asleep = *b;
    fpActive = NULL;
    assert(!fk_1_fpReady(b) && !fk_1_fpSlice(b));
    assert(!memcmp(b, &asleep, sizeof asleep));
    Record *a = activate(1);
    W t = fk_1_fipNew(4), page = a->page;
    assert(t && fk_3_fipPoke(t, 0, 42));
    DENIED(fk_0_fipReject(), 15);
    DENIED(fk_2_fipTrim(t + 16, 2), 14);
    assert(fk_2_fipTrim(t, 2) && a->len == 2 && a->page == page);
    DENIED(fk_2_fipTrim(t, 3), 14);
    DENIED(fk_2_fipPeek(t, 2), 4);
    DENIED(fk_2_fipPost(t, 3), 6);
    DENIED(fk_0_fipRecv(), 7);
    fpActive = NULL;
    assert(!fk_0_fipReject() && !fk_2_fipPost(t, 7) && !fk_0_fipRecv() && !fk_2_fipTrim(t, 0));
    assert(!a->wait && !a->fault && a->len == 2 && !b->from);
    activate(1);
    assert(fk_2_fipPost(t, 7) && b->bytes == 2 && b->wait == 9);
    W next = fk_1_fipNew(1);
    DENIED(fk_2_fipPost(t, 7), 6);
    assert(fk_2_fipTrim(next, 0) && !a->len);
    Record src = *a, dst = *b;
    src.wait = 7;
    assert(!fk_2_fipPost(next, 7) && !fk_1_fpReady(a));
    assert(!memcmp(a, &src, sizeof src) && !memcmp(b, &dst, sizeof dst));
    assert(fk_1_fpReady(b) && !b->wait);
    activate(7);
    W u = fk_0_fipRecv();
    assert(u && fk_2_fipPeek(u, 0) == 42 && fk_1_fipDrop(u));
    assert(fk_1_fpReady(a) && !a->wait);
    activate(1);
    assert(fk_2_fipPost(next, 7) && b->from == 1 && !b->bytes);
    t = fk_1_fipNew(1);
    assert(!fk_2_fipPost(t, 7) && a->wait == 7 && !fk_1_fpReady(a));
    assert(!fk_2_fpRetire(b, 0) && !fk_1_fpReady(b));
    assert(fk_1_fpReady(a) && !a->wait);
    DENIED(fk_2_fipPost(t, 7), 6);
    assert(fk_1_fipDrop(t));
    assert(!fk_0_fipRecv() && a->wait == 9);
    assert(!fk_2_fpRetire(a, 0) && !a->wait);
    fpActive = NULL;
    permutation();
}

static void slices(void) {
    for (W weight = 1; weight <= 4; ++weight) {
        Record *r = &fpContexts[weight];
        r->role = 11; // Scenario runSpin
        r->weight = weight;
        r->fuel = weight + 1;
        assert(fk_1_fpSlice(r) == 1 && !fpActive);
        assert(r->ticks == weight && r->fuel == 1 && r->alive);
        if (weight == 1) assert(fk_1_fpSlice(r) == 1 && !r->fuel);
        assert(fk_1_fpSlice(r) == 2 && !fpActive);
        assert(!r->alive && r->fault == 2 && !r->fuel && r->ticks == weight + 1);
        assert(!fk_1_fpSlice(r) && r->ticks == weight + 1);
    }
}

static void settle(W prior) {
    Record *r = activate(6);
    r->retries = 2;
    W boots = r->boots;
    memset(r->cells, 0xa5, sizeof r->cells);
    memset(fpStacks[5], 0xa5, sizeof fpStacks[5]);
    assert(!fk_0_fipRecv() && r->wait == 9 && !fk_1_fpReady(r));
    fpActive = NULL;
    assert(fk_1_fpSettle(prior) == (prior ? 1 : 75));
    assert(!r->alive && !r->retries && r->boots == boots && r->fault == 13);
    assert(!r->wait && !r->pc && !r->fuel);
    for (int i = 0; i < 32; ++i) assert(!r->cells[i]);
    for (unsigned i = 0; i < sizeof fpStacks[5]; ++i) assert(!fpStacks[5][i]);
    assert(fpContexts[1].fault == 2 && fk_1_fpSettle(prior) == prior);
}
int main(void) {
    assert(!fk_0_fipSelf());
    memset(fpBuffers, 0xa5, sizeof fpBuffers);
    for (W i = 1; i <= 8; ++i)
        assert(fk_6_fpSpawn(i, 1, i == 1 ? 251 : 255, 0, 100, 0));
    permutation();
    transfer();
    cycle();
    lifetime();
    waits();
    slices();
    Record live = fpContexts[5];
    settle(0);
    fpContexts[5] = live;
    settle(1);
    puts("FIP record gates passed");
}
