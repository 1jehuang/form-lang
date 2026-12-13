#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t U;
typedef U Fn(U, U);
#define DECL(i) extern Fn kp_stage##i, kp_finish##i, kp_leave##i, kp_reap##i, kp_ready##i
DECL(0); DECL(1); DECL(2); DECL(3);
extern Fn broken_copy, broken_publish;
#define ROW(i) {kp_stage##i, kp_finish##i, kp_leave##i, kp_reap##i, kp_ready##i}
static Fn *const table[4][5] = {ROW(0), ROW(1), ROW(2), ROW(3)};
enum { FREE, STAGED, LIVE, ZOMBIE };
enum { STAGE, FINISH, LEAVE, REAP, READY };
static U ram[184] __attribute__((section(".arena"), aligned(4096)));
static U model[184];
static unsigned calls;

static void reset(void) {
    for (unsigned j = 0; j < 184; ++j) model[j] = UINT64_MAX - 7919*j;
    memset(model+80, 0, 16*sizeof(U));
    model[60] = 64;
    for (unsigned i = 0; i < 4; ++i) model[67+4*i] = 64+4*((i+1)%4);
    memcpy(ram, model, sizeof ram);
}

static U oracle(unsigned i, unsigned op, U gen, U x) {
    U *p = model + 80 + 4*i;
    unsigned dst = 136 + 8*i;
    if (op == READY) return p[1] == LIVE;
    if (p[2] != gen) return 0;
    switch (op) {
    case STAGE:
        if (p[1] != FREE || gen == UINT64_MAX) return 0;
        p[1] = STAGED;
        return ++p[2];
    case FINISH:
        if (p[1] != STAGED) return 0;
        if (x < 136 || x > dst) { p[1] = FREE; return 0; }
        memcpy(model+dst, model+128, 8*sizeof(U));
        p[1] = LIVE;
        p[0] = 1;
        return 1;
    case LEAVE:
        if (p[1] != LIVE) return 0;
        p[0] = 0;
        p[1] = ZOMBIE;
        p[3] = x;
        return 1;
    case REAP:
        if (p[1] != ZOMBIE) return 0;
        model[61] = p[3];
        p[3] = 0;
        p[1] = FREE;
        return 1;
    default: abort();
    }
}

static void check(unsigned i, unsigned op, U gen, U x) {
    ++calls;
    U want = oracle(i, op, gen, x);
    U got = table[i][op](gen, x);
    if (want != got || memcmp(ram, model, sizeof ram)) {
        fprintf(stderr, "call %u slot %u op %u generation %" PRIu64 " x %" PRIu64
                " expected %" PRIu64 " got %" PRIu64 "\n", calls,i,op,gen,x,want,got);
        for (unsigned j=0; j<184; ++j)
            if (model[j] != ram[j]) fprintf(stderr, "word %u differs\n", j);
        exit(1);
    }
}

static void mutation(Fn *bad, U end) {
    reset();
    check(0,STAGE,0,0);
    U expected = oracle(0,FINISH,1,end);
    U got = bad(1,end);
    if (got == expected && !memcmp(ram,model,sizeof ram)) {
        fprintf(stderr,"mutation escaped oracle\n");
        exit(1);
    }
}

int main(void) {
    const U max = UINT64_MAX;
    const U generations[] = {0,1,2,1ULL<<63,max-1,max};
    for (unsigned i=0; i<4; ++i) {
        const U ends[] = {0,127,128,135,136,136+8*i,137+8*i,168,169,max};
        for (unsigned ph=FREE; ph<=ZOMBIE; ++ph)
        for (unsigned g=0; g<6; ++g)
        for (unsigned token=0; token<6; ++token)
        for (unsigned op=STAGE; op<=READY; ++op)
        for (unsigned e=0; e<10; ++e) {
            reset();
            U *p = model+80+4*i;
            p[0] = ph == LIVE;
            p[1] = ph;
            p[2] = generations[g];
            p[3] = ph == ZOMBIE ? max : 0;
            memcpy(ram,model,sizeof ram);
            check(i,op,generations[token],ends[e]);
        }
    }
    reset();
    for (U g=0; g<100; g+=2) {
        for (unsigned i=0; i<4; ++i) {
            check(i,STAGE,g,0);
            check(i,READY,0,0);
            check(i,FINISH,g+1,135);
            check(i,FINISH,g+1,136);
            check(i,STAGE,g+1,0);
            check(i,FINISH,g+1,136);
            check(i,FINISH,g+2,136);
            check(i,READY,0,0);
            check(i,LEAVE,g,42);
            check(i,REAP,g+2,0);
            unsigned j=136+8*i+(g%8);
            ram[j] = model[j] = g+i;
        }
        for (unsigned k=4; k>0; --k) {
            unsigned i=k-1;
            check(i,LEAVE,g+2,max-g-i);
            check(i,READY,0,0);
            check(i,LEAVE,g+2,1);
            check(i,STAGE,g+2,0);
            check(i,REAP,g,0);
            check(i,REAP,g+2,0);
            check(i,REAP,g+2,0);
        }
    }
    mutation(broken_copy,136);
    mutation(broken_publish,135);
    printf("PASS: %u native calls, whole arena checked, both mutants detected\n", calls);
}
