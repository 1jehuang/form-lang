/* Blocking service pump. Form owns the document, the command transitions
 * and the decision whether to rasterize. The parent separately checks the
 * response kind and length before accepting any renderer-supplied bytes. */
#include "font.h"
#include "agent.h"
#include <stdlib.h>

_Static_assert(sizeof(Command) == 16 && offsetof(Command, len) == 12, "request ABI");
_Static_assert(sizeof(Reply) == 4652 && offsetof(Reply, title) == 44 &&
               offsetof(Reply, target) == 300 && offsetof(Reply, status) == 4396, "reply ABI");

enum Service { ABORT, PUBLISH, FETCH, GLYPHS, SURFACE, REPORT, OBSERVE_PAGE, HINTS };

static int fail(const char *reason) {
    Reply r = {.kind = FAILURE};
    label(r.status, sizeof r.status, reason);
    send_all(1, &r, sizeof r);
    return 1;
}

static bool dispatch(RendererState *f, Fonts *fonts, const Command *cmd, bool limited) {
    Doc *d = PTR(Doc, f->doc);
    Reply *r = PTR(Reply, f->reply);
    unsigned char *bytes = PTR(unsigned char, f->bytes);
    Word read = brCommand(W(f), W(cmd), limited);
    if (!read || !receive(0, bytes, cmd->len) ||
        (read == 2 && !receive(0, STR(f->search), URL_CAP))) return false;
    Word service = brDispatch(W(f));
    for (;;) {
        switch (service) {
        case PUBLISH: {
            bool sent = send_all(1, r, sizeof *r) && send_all(1, STR(f->output), r->bytes);
            if (f->deferred && d->pixels) {
                free(PTR(void, d->pixels));
                d->pixels = f->output = 0;
            }
            return sent;
        }
        case FETCH: {
            unsigned len;
            if (!send_all(1, r, sizeof *r) || !receive(0, &len, sizeof len) ||
                len > ASSET_CAP || !receive(0, bytes, len)) return false;
            Bitmap *image = r->kind == IMAGE && len ? decode_image(bytes, len, &f->budget) : NULL;
            service = brAssetReady(W(f), len, W(image));
            break;
        }
        case GLYPHS:
            if (supply_glyphs(fonts) != 1) return false;
            service = brLayoutPass(W(f));
            break;
        case SURFACE: {
            void *pixels = realloc(PTR(void, d->pixels), d->width * d->height * 4);
            if (!pixels) return false;
            d->pixels = W(pixels);
            service = brSurfaceReady(W(f));
            break;
        }
        case REPORT: return inspect(d);
        case OBSERVE_PAGE: return observe(d, cmd->a, PTR(Match, f->match));
        case HINTS: return form_hints(d);
        default: return false;
        }
    }
}

int renderer(void) {
    RendererState *f = PTR(RendererState, brFrameInit());
    Doc *d = PTR(Doc, f->doc);
    Fonts *fonts = open_fonts(d);
    if (!fonts) return fail("Install the Liberation Sans and Mono fonts");
    bool limited;
    if (!restrict_renderer(&limited)) return fail("Cannot isolate the renderer");
    Command cmd;
    while (receive(0, &cmd, sizeof cmd)) {
        if (!dispatch(f, fonts, &cmd, limited)) {
            static const char *errors[] = {"Cannot render page", "Document memory limit",
                "HTML limit exceeded", "Stylesheet limit exceeded", "Layout limit exceeded",
                "Font atlas limit exceeded"};
            return fail(errors[d->error <= 5 ? d->error : 0]);
        }
    }
    return f->opened ? 0 : fail("Cannot render page");
}
