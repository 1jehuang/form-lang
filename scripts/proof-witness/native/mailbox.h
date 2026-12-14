#ifndef FORM_WITNESS_MAILBOX_H
#define FORM_WITNESS_MAILBOX_H
#include <stdint.h>
#include <stddef.h>

/* Offline pilot, not a public guest or shared-memory ABI. Single trusted
 * caller, private initialized storage. No concurrent access or reset. */
enum { EMPTY, PACKET, OVERFLOW, READY };
enum { REJECTED, CANCELLED, INVALID, RESULT };
struct slot { uint8_t tag, lo, hi, data[268]; };
_Static_assert(sizeof(struct slot) == 271, "slot layout");
struct account { uint64_t epoch, fuel; };
struct device {
    uint64_t global, credit[2];
    struct account owner[2];
    uint64_t turn;
    struct slot slot[2];
    uint64_t arena[256];
};
/* Match KServiceDeviceImage on little-endian x86-64. The 2-byte alignment
 * gap before the transient arena is not part of the retained image. */
enum { RETAINED_BYTES = 606 };
_Static_assert(offsetof(struct device, slot) == 64, "word image");
_Static_assert(offsetof(struct device, slot) + 2*sizeof(struct slot) == RETAINED_BYTES,
               "retained image");
_Static_assert(offsetof(struct device, arena) == 608, "arena alignment");
/* Return 1 for transition, 0 for backpressure/no change, -1 for fatal stop.
 * An overflow notice needs no buffer. For normal packets src must name n
 * readable bytes disjoint from the device for the duration of this call. */
int offer(struct device *, unsigned, const uint8_t *src, size_t n);
int release(struct device *, unsigned, uint64_t);
int service(struct device *);
#endif
