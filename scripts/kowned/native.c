#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t W;
typedef W operation(W pid, W v, W frame, W epoch);
extern operation issue0, issue1, issue2, issue3, revoke0, revoke1, revoke2, revoke3;
static operation *const ops[2][4] = {
    {revoke0, revoke1, revoke2, revoke3}, {issue0, issue1, issue2, issue3}
};
static W arena[512] __attribute__((section(".arena"), aligned(4096)));
static W model[512];
static unsigned calls, accepted[2];

static void protect(int flags) {
    if (mprotect(arena, sizeof arena, flags)) {
        perror("mprotect");
        exit(1);
    }
}

// Independent policy oracle: find outstanding issues by scanning PTEs,
// not by consulting the generated code's reverse index.
static void step(int put, W i, W pid, W v, W p, W g) {
    W ok = 0;
    if (pid == i && v < 4 && p >= 64 && p < 80 && (p-64)/8 == i/2 &&
        g != UINT64_MAX && model[p-16] == g) {
        W a = 8 + 4*i + v;
        if (put) {
            ok = model[a] == 0;
            for (int j = 8; j < 24; ++j) if (model[j] == p) ok = 0;
            if (ok) {
                model[a] = p;
                model[p-32] = a;
            }
        } else if (model[a] == p) {
            ok = 1;
            model[a] = model[p-32] = 0;
            ++model[p-16];
        }
    }
    W got = ops[put][i](pid, v, p, g);
    ++calls;
    if (got != ok || memcmp(model, arena, sizeof model)) {
        fprintf(stderr, "call %u put=%d process=%lu pid=%lu v=%lu frame=%lu g=%lu got=%lu expected=%lu\n",
                calls, put, i, pid, v, p, g, got, ok);
        exit(1);
    }
    accepted[put] += ok;
}

int main(void) {
    for (int a = 0; a < 512; ++a)
        if (a < 8 || (a >= 24 && a < 32) || a >= 64) model[a] = UINT64_MAX-a;
    model[79-16] = UINT64_MAX-1;
    memcpy(arena, model, sizeof model);
    protect(PROT_NONE);
    for (W i = 0; i < 4; ++i) {
        W p = 64 + 8*(i/2);
        for (int put = 0; put <= 1; ++put) {
            operation *op = ops[put][i];
            if (op(i^1,0,p,0) || op(i,4,p,0) || op(i,0,p^8,0) ||
                op(i,0,p,UINT64_MAX)) {
                fputs("invalid request passed bounds guard\n", stderr);
                return 1;
            }
        }
    }
    protect(PROT_READ | PROT_WRITE);
    puts("PASS 32 rejected calls with inaccessible metadata");
    step(1,0,0,0,64,0);
    protect(PROT_READ);
    step(1,0,0,1,64,0); // same-process alias
    step(1,1,1,0,64,0); // sibling double issue
    step(1,0,0,0,65,0); // replace live slot
    step(1,2,2,0,64,0); // foreign range
    step(0,1,0,0,64,0); // forged PID
    step(0,1,1,0,64,0); // sibling revoke
    step(0,0,0,0,65,0); // wrong frame
    protect(PROT_READ | PROT_WRITE);
    step(0,0,0,0,64,0);
    step(0,0,0,0,64,0); // duplicate revoke
    step(1,0,0,0,64,0); // old issue
    step(1,0,0,0,64,1);
    step(0,0,0,0,64,0); // ABA revoke
    step(0,0,0,0,64,1);
    step(1,1,1,0,64,2); // transfer after release
    step(1,3,3,3,79,UINT64_MAX-1);
    step(0,3,3,3,79,UINT64_MAX-1);
    step(1,3,3,3,79,UINT64_MAX); // exhausted
    const W edges[] = {0,1,2,3,4,63,64,71,72,79,80,UINT64_MAX-1,UINT64_MAX};
    for (W i = 0; i < 4; ++i)
        for (unsigned k = 0; k < sizeof edges / sizeof *edges; ++k)
            for (int put = 0; put <= 1; ++put) {
                W p = 66 + 8*(i/2), g = model[p-16];
                step(put,i,edges[k],1,p,g);
                step(put,i,i,edges[k],p,g);
                step(put,i,i,1,edges[k],g);
                step(put,i,i,1,p,edges[k]);
            }
    // Rotate every frame through every process and virtual slot.
    for (int round = 0; round < 64; ++round)
        for (W i = 0; i < 4; ++i)
            for (W v = 0; v < 4; ++v) {
                W old = model[8 + 4*i + v];
                if (old) step(0,i,i,v,old,model[old-16]);
                for (W p = 64; p < 80; ++p) {
                    W g = model[p-16];
                    step(1,i,i,v,p,g);
                    step(1,i^1,i^1,v,p,g);
                    step(0,i,i,v,p,g);
                    step(0,i^1,i^1,v,p,g);
                }
            }
    printf("PASS %u x64 calls: %u issues, %u revokes, %u rejections, full arena checked after each\n",
           calls, accepted[1], accepted[0], calls-accepted[0]-accepted[1]);
}
