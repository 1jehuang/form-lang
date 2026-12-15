#ifndef FORM_REQUEST_H
#define FORM_REQUEST_H
#include <stdint.h>
#include <stddef.h>

enum { EMPTY, PACKET, OVERFLOW, READY };
enum { REJECTED, CANCELLED, INVALID, RESULT };
struct slot { uint8_t tag, lo, hi, data[268]; };
_Static_assert(sizeof(struct slot) == 271, "slot layout");
struct account { uint64_t epoch, fuel; };
#endif
