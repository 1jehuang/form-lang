/* Only linked by test_agent.py. Wrap Form-to-Form (arity-prefixed) calls in
 * the renderer. No logging, extra descriptors or changes to its sandbox. */
#include "../browser.h"
#include <stdio.h>

static unsigned parses, layouts, scripts, edits, activations, paints, unexpected_surface;

Word __wrap_fk_3_brParse(Word d, Word src, Word len) {
    ++parses;
    return brParse(d, src, len);
}

Word __wrap_fk_1_brLayout(Word d) {
    ++layouts;
    if (PTR(Doc, d)->pixels) ++unexpected_surface;
    return brLayout(d);
}

Word __wrap_fk_2_brRun(Word d, Word src) {
    ++scripts;
    return brRun(d, src);
}

Word __wrap_fk_4_brEdit(Word d, Word p, Word len, Word op) {
    ++edits;
    return brEdit(d, p, len, op);
}

Word __wrap_fk_4_brActivate(Word d, Word pointer, Word web, Word out) {
    ++activations;
    return brActivate(d, pointer, web, out);
}

Word __wrap_fk_1_brPaint(Word d) {
    ++paints;
    return brPaint(d);
}

Word __wrap_fk_5_brSelected(Word d, Word a, Word b, Word buf, Word cap) {
    if (PTR(Doc, d)->pixels) ++unexpected_surface;
    if (cap != CLIP_CAP) return brSelected(d, a, b, buf, cap);
    return snprintf(STR(buf), cap, "%u %u %u %u %u %u %u", parses, layouts, scripts,
                    edits, activations, paints, unexpected_surface);
}
