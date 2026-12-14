/* Hosted driver for trusted MailVectors.lean output, never part of pilot.o. */
#include "mailbox.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t events;
#define CHECK(x) do { if (!(x)) { fprintf(stderr,"event %zu: %s\n",events,#x); exit(1); } } while(0)
static uint64_t number(void) {
    uint64_t x;
    CHECK(scanf("%" SCNu64, &x) == 1);
    return x;
}
static void match(uint64_t x) {
    uint64_t expected = number();
    if (x != expected) {
        fprintf(stderr,"event %zu: expected %" PRIu64 ", got %" PRIu64 "\n",events,expected,x);
        exit(1);
    }
}
static void words(struct device *d, int init) {
    uint64_t *fields[] = {&d->global,&d->credit[0],&d->credit[1],
        &d->owner[0].epoch,&d->owner[0].fuel,&d->owner[1].epoch,&d->owner[1].fuel,&d->turn};
    for (size_t k=0; k<8; ++k) {
        if (init) *fields[k] = number(); else match(*fields[k]);
    }
    CHECK(d->turn <= 1);
}
int main(int argc, char **argv) {
    CHECK(argc == 2);
    FILE *images = fopen(argv[1], "rb");
    CHECK(images);
    struct device d = {0};
    char op[16];
    size_t histories = 0, replies[4] = {0};
    while (scanf("%15s",op) == 1) {
        if (!strcmp(op,"init")) {
            memset(&d,0,sizeof d);
            words(&d,1);
            ++histories;
            continue;
        }
        CHECK(histories);
        ++events;
        struct slot before[2];
        memcpy(before,d.slot,sizeof before);
        if (!strcmp(op,"poll")) {
            CHECK(service(&d) >= 0);
        } else {
            uint64_t i=number(), n=number();
            CHECK(i<2);
            if (!strcmp(op,"release")) {
                release(&d,(unsigned)i,n);
            } else {
                CHECK(!strcmp(op,"offer") && n<=269);
                uint8_t packet[268];
                if (n<=268) for (size_t k=0; k<n; ++k) {
                    uint64_t b=number();
                    CHECK(b<=255);
                    packet[k]=(uint8_t)b;
                }
                offer(&d,(unsigned)i,n<=268 ? packet : NULL,n);
                if (before[i].tag==EMPTY && n<=268) {
                    CHECK(n==d.slot[i].lo+256u*d.slot[i].hi);
                    CHECK(!memcmp(packet,d.slot[i].data,n));
                }
            }
        }
        CHECK(scanf("%15s",op)==1 && !strcmp(op,"state"));
        words(&d,0);
        uint8_t expected[RETAINED_BYTES];
        CHECK(fread(expected,1,sizeof expected,images)==sizeof expected);
        CHECK(!memcmp(expected,&d,sizeof expected));
        for (size_t i=0; i<2; ++i) {
            const struct slot *s=&d.slot[i];
            match(s->tag);
            if (before[i].tag==s->tag) CHECK(!memcmp(&before[i],s,sizeof *s));
            size_t n=s->lo+256u*s->hi;
            CHECK(n<=268);
            if (s->tag==READY) {
                CHECK(n==2 && s->data[0]<=RESULT);
                match(s->data[0]); match(s->data[1]);
                if (before[i].tag!=READY) ++replies[s->data[0]];
            } else {
                CHECK(s->tag==PACKET || !n);
                match(0); match(0);
            }
            for (size_t k=n; k<sizeof s->data; ++k) CHECK(!s->data[k]);
        }
        for (size_t k=0; k<256; ++k) CHECK(!d.arena[k]);
    }
    CHECK(fgetc(images)==EOF && feof(images) && !ferror(images));
    CHECK(fclose(images)==0);
    CHECK(feof(stdin) && events>=1000 && histories>=3);
    for (unsigned j=0; j<4; ++j) CHECK(replies[j]);
    printf("PASS: %zu histories, %zu events, %zu rejected, %zu cancelled, %zu invalid, %zu results\n",
        histories,events,replies[0],replies[1],replies[2],replies[3]);
}
