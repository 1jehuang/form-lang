#include "mailbox.h"

/* Keep controller stores on their source side of port I/O. This compiler
 * barrier does not establish device delivery or physical memory ordering. */
static inline uint8_t read_port(uint16_t port) {
    uint8_t value;
    __asm__ volatile("inb %1,%0" : "=a"(value) : "d"(port) : "memory");
    return value;
}

static inline void write_port(uint16_t port, uint8_t value) {
    __asm__ volatile("outb %0,%1" : : "a"(value), "d"(port) : "memory");
}

#include "serial_window.inc"
