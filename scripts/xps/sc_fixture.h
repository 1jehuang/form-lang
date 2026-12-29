#ifndef XPS_SC_FIXTURE_H
#define XPS_SC_FIXTURE_H

#include "sc_aperture.h"

/* Isolated close-vector preconditions only. The ordinary full probe and
 * the installed-image guest derive every one of these fields themselves. */
static uint64_t *scFixture(unsigned serial) {
    static _Alignas(4096) uint64_t a[0x300000/8];
    memset(a+0xd000/8,0,4096);
    a[0xdf00/8]=14;
    a[0xdf08/8]=(uintptr_t)scBar;
    a[0xde00/8]=serial;
    memset(scWindow,0xc7,sizeof scWindow);
    memcpy(scOracle,scWindow,sizeof scWindow);
    scSample(0x2804,0xffd4fffe);
    scSample(0x280c,0x93fffe10);
    return a;
}

#endif
