#ifndef FORM_KCLONE_H
#define FORM_KCLONE_H
#include <stdint.h>
/* SysV AMD64. GP-relative uint64_t indices, exclusive limits. Returns 1 or 0. */
uint64_t form_kclone(uint64_t child, uint64_t parent, uint64_t words,
                     uint64_t child_end, uint64_t parent_end);
#endif
