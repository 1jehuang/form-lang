/* Host only. Replace port operations, not the transfer loop, controller,
 * generated interpreter or reset. Check each prefix of a full window. */
#include "mailbox.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static uint8_t read_port(uint16_t port);
static void write_port(uint16_t port, uint8_t value);
#include "serial_window.inc"

enum { START = 5, STRIDE = 2+268+3+1, END = START+6*STRIDE };
static const uint8_t epochs[] = {0,1,2,2,2,3};
static const uint8_t committed[] = {1,2,2,3,3,4};
static const uint8_t tags[] = {RESULT,RESULT,REJECTED,CANCELLED,REJECTED,CANCELLED};
static unsigned pos, stop, reads, delay;
static uint8_t error;
static unsigned malformed; /* decisive byte (high length or echo), END if valid */
static int blocked;

static void zero(const void *ptr, size_t bytes) {
    const unsigned char *p = ptr;
    while (bytes--) assert(!*p++);
}

/* Publication must precede even the first reply byte. The slot remains
 * ready through the ACK read, then must be empty before the next header.
 * A status poll (output == -1) exposes state but not data direction. */
static uint8_t event(int output) {
    assert(pos < END);
    unsigned offset = pos < START ? 0 : pos-START;
    unsigned i = offset/STRIDE, k = offset%STRIDE;
    unsigned n = i + (k >= 270);
    assert(d.global == 6-n && d.credit[0] == 6-n);
    assert(d.owner[0].epoch == (n ? committed[n-1] : 0));
    assert(d.owner[0].fuel == (n >= 2 ? 0 : 512-256*n));
    if (k < 270) {
        zero(&d.slot[0],sizeof d.slot[0]);
        assert(output == -1 || output == (pos < START));
        if (pos < START) return (uint8_t)"MAIL\n"[pos];
        if (k == 0) return pos+1 == malformed ? 13 : 12; /* 269 or 268, LE */
        if (k == 1 || k == 13 || k >= 14) return 1;
        if (k == 2) return epochs[i];
        if (k == 10) return tags[i] == CANCELLED;
        if (k == 11) return 41;
        return 0;
    }
    uint8_t reply[] = {tags[i], i < 2 ? 41 : 0, 5-i};
    assert(d.slot[0].tag == READY && d.slot[0].lo == 2 && !d.slot[0].hi);
    assert(!memcmp(d.slot[0].data,reply,2));
    zero(d.slot[0].data+2,sizeof d.slot[0].data-2);
    if (k == 270) {
        zero(packet,sizeof packet);
        zero(d.arena,sizeof d.arena);
    }
    assert(output == -1 || output == (k != 273));
    if (k != 273) return reply[k-270];
    return pos == malformed ? (uint8_t)(6-i) : reply[2];
}

static uint8_t read_port(uint16_t port) {
    if (port == 0x3fd) {
        assert(pos <= stop && pos < END);
        ++reads;
        if (pos == stop) {
            if (!blocked) {
                (void)event(-1); /* before failure cleanup, once even on timeout */
                blocked = 1;
            }
            return error;
        }
        if (delay) { --delay; return 0; }
        return 0x21;
    }
    assert(port == 0x3f8 && pos < stop);
    uint8_t b = event(0);
    ++pos;
    return b;
}

static void write_port(uint16_t port, uint8_t value) {
    assert(port == 0x3f8 && pos < stop && value == event(1));
    ++pos;
}

static void run(unsigned cutoff, uint8_t status, unsigned bad, unsigned wait) {
    pos = reads = 0;
    blocked = 0;
    stop = cutoff;
    error = status;
    malformed = bad;
    delay = wait;
    int result = serial_cases();
    /* Status precedes transfer, so a tie leaves the decisive byte unread. */
    int hit = stop < END && stop <= bad;
    assert(blocked == hit);
    assert(result == (stop == END && bad == END));
    assert(pos == (bad < stop ? bad+1 : stop));
    assert(reads == pos + wait + (!hit ? 0 : status ? 1 : 1000000));
    zero(packet,sizeof packet);
    zero(&d,sizeof d);
}

int main(void) {
    run(END,0,END,999999); /* ready on the last permitted read */
    for (unsigned k = 0; k < END; ++k)
        for (unsigned bit = 1; bit <= 4; ++bit)
            run(k,0x21 | (1u << bit),END,0); /* error overrides ready */
    for (unsigned i = 1; i <= 6; ++i) run(END,0,START+i*STRIDE-1,0);
    const unsigned stalls[] = {0,START,START+1,START+269,START+270,START+271,START+272,END-1};
    for (size_t i = 0; i < sizeof stalls/sizeof *stalls; ++i) run(stalls[i],0,END,0);

    /* The valid sweep already crosses every bit with every position. Rotate
     * bits here and sweep just two candidates, including all reply TX cuts. */
    const unsigned header = END-STRIDE+1;
    for (unsigned k = 0; k < END; ++k) {
        uint8_t status = 0x21 | (2u << (k%4));
        run(k,status,END-1,0);
        if (k <= header) run(k,status,header,0);
    }
    /* A final echo has no successor. Use the penultimate echo to expose
     * any attempt to poll the next header after rejection. */
    run(header+1,0x23,header,0);
    run(END-1,0x31,header,0);
    run(END-STRIDE,0x23,END-STRIDE-1,0);
    run(END-1,0x31,END-STRIDE-1,0);
    printf("PASS: %u line-error cutoffs, 6 wrong tickets, 8 stalls and last-read success. "
           "Strict cuts: %u wrong-echo, %u oversized-header, 4 malformed-first. Host only.\n",
           4u*END,(unsigned)END,header+1);
}
