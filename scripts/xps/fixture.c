/* Linux-only, serial test double for the two EFIAPI calls. No host firmware
   interfaces, physical addresses or executable buffers. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <zlib.h>

#define EFIAPI __attribute__((ms_abi))
extern uint64_t EFIAPI efi_main(void *, void *);

typedef struct {
    uint64_t signature;
    uint32_t revision, size, checksum, reserved;
} Header;
typedef struct Console Console;
typedef uint64_t EFIAPI (*Print)(Console *, const uint16_t *);
typedef uint64_t EFIAPI (*ReadMap)(uint64_t *, void *, uint64_t *, uint64_t *, uint32_t *);
struct Console { void *reset; Print print; };
typedef struct {
    Header header;
    void *preceding[4];
    ReadMap get;
    void *tail[36];
} Services;
typedef struct {
    Header header;
    void *preceding[5];
    Console *console;
    void *other[3];
    Services *boot;
    uint64_t count;
    void *tables;
} System;
_Static_assert(offsetof(System, console) == 64 && offsetof(System, boot) == 96, "system");
_Static_assert(offsetof(Services, get) == 56 && offsetof(Console, print) == 8, "services");

typedef struct {
    uint64_t size, stride, version, map_status, print_status;
    uint64_t maps, prints, fault;
    char text[128];
} Call;
static Call *logbook;
static const void *records;
static size_t length;
static Console *console;

static uint64_t EFIAPI read_map(uint64_t *size, void *buffer, uint64_t *key,
                               uint64_t *stride, uint32_t *version) {
    Call *c = logbook;
    c->maps++;
    /* Exercise the actual fifth argument and shadow-space call. */
    if (!size || !buffer || *size != 65536 || (uintptr_t)buffer % 8 ||
        (uintptr_t)key != (uintptr_t)size + 8 || (uintptr_t)stride != (uintptr_t)size + 16 ||
        (uintptr_t)version != (uintptr_t)size + 24 ||
        *stride || *version || length > *size || c->maps != 1 || c->prints) {
        c->fault = 1;
        return UINT64_MAX;
    }
    *size = c->size;
    if (c->map_status) return c->map_status;
    *key = 0x123456789abcdef0;
    *stride = c->stride;
    *version = (uint32_t)c->version;
    if (length) memcpy(buffer, records, length);
    return 0;
}

static uint64_t EFIAPI show(Console *self, const uint16_t *s) {
    Call *c = logbook;
    c->prints++;
    if (console != self || !s || c->maps != 1 || c->prints != 1 || c->map_status) {
        c->fault = 2;
        return UINT64_MAX;
    }
    for (size_t i = 0; i < sizeof(c->text); ++i) {
        if (s[i] > 127) break;
        c->text[i] = (char)s[i];
        if (!s[i]) return c->print_status;
    }
    c->fault = 3;
    return UINT64_MAX;
}

static void seal(Header *h) {
    h->checksum = 0;
    h->checksum = (uint32_t)crc32(0, (const Bytef *)h, h->size);
}

/* Confirm the invoked symbol is the one whose bytes were inspected. */
uintptr_t fixture_entry(void) { return (uintptr_t)&efi_main; }

/* Recompute CRCs unless the defect is in the checksum or an oversized table. */
uint64_t exercise(Call *trace, const void *data, size_t bytes, unsigned change) {
    if (change > 15) return UINT64_MAX;
    Console output = {NULL, show};
    Services services = {.header = {0x56524553544f4f42, 0x20064, sizeof(Services), 0, 0},
                         .get = read_map};
    System table = {.header = {0x5453595320494249, 0x20064, sizeof(System), 0, 0},
                    .console = &output, .boot = &services};
    logbook = trace;
    records = data;
    length = bytes;
    switch (change) {
    case 0: case 1: case 2: case 3: break;
    case 4: table.header.signature ^= 1; break;
    case 5: services.header.signature ^= 1; break;
    case 6: table.header.size = 103; break;
    case 7: services.header.size = 63; break;
    case 8: table.boot = NULL; break;
    case 9: services.get = NULL; break;
    case 10: table.console = NULL; break;
    case 11: output.print = NULL; break;
    case 12: services.header.reserved = 1; break;
    case 13: table.header.revision = 0x10000; break;
    case 14: case 15: break;
    }
    seal(&table.header);
    seal(&services.header);
    if (change == 2) table.count ^= 1;
    if (change == 3) services.header.checksum ^= 1;
    if (change == 14) table.header.size = 4097;
    if (change == 15) services.header.size = 4097;
    System before = table;
    Services boot_before = services;
    console = &output;
    uint64_t result = efi_main(&table, change == 1 ? NULL : &table);
    console = NULL;
    logbook = NULL;
    records = NULL;
    length = 0;
    if (memcmp(&before, &table, sizeof(table)) || memcmp(&boot_before, &services, sizeof(services)))
        trace->fault = 4;
    return result;
}
