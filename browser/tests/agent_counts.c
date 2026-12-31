/* Only linked by test_agent.py. Count calls to the actual pinned routines in
 * the renderer. No logging, extra descriptors or changes to its sandbox. */
#include "../browser.h"
#include <stdio.h>

static unsigned parses, layouts, scripts, edits, activations, paints, unexpected_surface;

Word __real_brParse(Word, Word, Word);
Word __wrap_brParse(Word d, Word src, Word len) {
    ++parses;
    return __real_brParse(d, src, len);
}

Word __real_brLayout(Word);
Word __wrap_brLayout(Word d) {
    ++layouts;
    if (PTR(Doc, d)->pixels) ++unexpected_surface;
    return __real_brLayout(d);
}

Word __real_brRun(Word, Word);
Word __wrap_brRun(Word d, Word src) {
    ++scripts;
    return __real_brRun(d, src);
}

Word __real_brEdit(Word, Word, Word, Word);
Word __wrap_brEdit(Word d, Word p, Word len, Word op) {
    ++edits;
    return __real_brEdit(d, p, len, op);
}

Word __real_brActivate(Word, Word, Word, Word);
Word __wrap_brActivate(Word d, Word pointer, Word web, Word out) {
    ++activations;
    return __real_brActivate(d, pointer, web, out);
}

Word __real_brPaint(Word);
Word __wrap_brPaint(Word d) {
    ++paints;
    return __real_brPaint(d);
}

Word __real_brSelected(Word, Word, Word, Word, Word);
Word __wrap_brSelected(Word d, Word a, Word b, Word buf, Word cap) {
    if (PTR(Doc, d)->pixels) ++unexpected_surface;
    if (cap != CLIP_CAP) return __real_brSelected(d, a, b, buf, cap);
    return snprintf(STR(buf), cap, "%u %u %u %u %u %u %u", parses, layouts, scripts,
                    edits, activations, paints, unexpected_surface);
}
