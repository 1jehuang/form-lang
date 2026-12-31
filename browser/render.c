/* Platform adapter in the document process. No DOM or CSS framework: only
 * Form owns parsing, styling, layout, paint, event targeting and script. */
#include "font.h"
#include "agent.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static struct {
    Doc doc;
    Node nodes[NODE_CAP];
    Word sheets[NODE_CAP];
    Draw draws[65536];
    Word crops[65536];
    Word pool[2 * INPUT_CAP], rules[INPUT_CAP / 8];
    Word work[32768], state[32768];
    char css[INPUT_CAP];
    unsigned char bytes[ASSET_CAP + 1];
    Fonts *fonts;
    bool web, basic, missing_css, deferred;
    Word anchor, extent;
    Match match;
    char search[URL_CAP];
    char query[129];
} page;

static bool fail(const char *reason) {
    Reply r = {.kind = FAILURE};
    label(r.status, sizeof r.status, reason);
    send_all(1, &r, sizeof r);
    return false;
}

static bool resize_page(Doc *d, unsigned w, unsigned h) {
    if (w < MIN_WIDTH || h < MIN_HEIGHT || w > MAX_WIDTH || h > MAX_HEIGHT) return false;
    if (!page.deferred) {
        void *pixels = realloc(PTR(void, d->pixels), (size_t)w * h * 4);
        if (!pixels) return false;
        d->pixels = W(pixels);
    }
    d->width = w;
    d->height = h;
    d->hover = 0;
    return true;
}

/* Collect only image and CSS requests. No script-facing transport. The
 * parent resolves each against the committed origin, not a supplied base. */
static bool assets(Doc *d) {
    size_t used = 0, budget = 32u << 20;
    unsigned count = 0;
    for (unsigned i = 0; i < d->count; ++i) {
        Node *n = &page.nodes[i];
        const char *url;
        unsigned kind;
        if (brEq(n->name, W("img"))) {
            kind = IMAGE;
            url = STR(brAttr(W(n), W("src")));
        } else if (brEq(n->name, W("link")) &&
                   brSame(brAttr(W(n), W("rel")), W("stylesheet")) &&
                   brSheetMatches(W(d), W(n), 1)) {
            kind = STYLESHEET;
            url = STR(brAttr(W(n), W("href")));
        } else continue;
        if (!url || !*url) continue;
        if (count >= 23 || strlen(url) >= URL_CAP) {
            if (kind == STYLESHEET) page.missing_css = true;
            continue;
        }
        ++count;
        Reply q = {.kind = kind};
        strcpy(q.target, url);
        unsigned len = 0;
        if (!send_all(1, &q, sizeof q) || !receive(0, &len, sizeof len) ||
            len > ASSET_CAP || !receive(0, page.bytes, len)) return false;
        if (kind == IMAGE) {
            if (len) n->image = W(decode_image(page.bytes, len, &budget));
        } else if (len && len + 1 <= INPUT_CAP - used) {
            page.sheets[i] = W(page.css + used);
            memcpy(page.css + used, page.bytes, len);
            used += len;
            page.css[used++] = 0;
        } else page.missing_css = true;
    }
    return true;
}

static bool open_document(Doc *d, Command cmd) {
    page.web = cmd.op == WEB_DOCUMENT;
    if (!resize_page(d, cmd.a, cmd.b) || cmd.len > INPUT_CAP ||
        !receive(0, page.bytes, cmd.len)) return false;
    page.bytes[cmd.len] = 0;
    if (!page.web) {
        if (!receive(0, page.search, sizeof page.search) || page.search[URL_CAP - 1]) return false;
        d->search = W(page.search);
    }
    if (!brParse(W(d), W(page.bytes), cmd.len) || !brControls(W(d)) || !assets(d)) return false;
    if (!page.web) {
        unsigned scripts = 0;
        for (Word i = 0; i < d->count; ++i) {
            Word src = brProgram(W(page.nodes + i));
            if (!src) continue;
            if (++scripts > 32) { d->message = W("Page script limit reached"); break; }
            if (!brRun(W(d), src)) break;
        }
    }
    return d->error == 0;
}

static bool cascade(Doc *d) {
    /* CSS copies are temporary. Computed styles are values or DOM pointers,
     * never borrowed rule strings. Clear the region before reuse by script. */
    Word mark = d->used;
    memset(page.rules, 0, sizeof page.rules);
    bool ok = brStyle(W(d), page.basic);
    memset(page.pool + mark/8, 0, d->used - mark);
    d->used = mark;
    return ok;
}

static bool reflow(Doc *d) {
    if (!cascade(d)) {
        /* Abandon the entire over-budget stylesheet pass, never a suffix of
         * it. Retry once per web document, without refetching any assets.
         * Local tests, allocation failures and other errors still fail. */
        if (!page.web || page.basic || d->error != 3) return false;
        page.basic = true;
        d->error = 0;
        if (!cascade(d)) return false;
    }
    /* Web pages have no script VM. Their disclosure table owns Doc_state. */
    if (page.web) brMenus(W(d));
    /* A relayout invalidates all retained draw indices. */
    page.match = (Match){0};
    page.anchor = page.extent = 0;
    for (unsigned pass = 0; pass < 5; ++pass) {
        memset(page.work, 0, sizeof page.work);
        if (!brLayout(W(d))) return false;
        int changed = supply_glyphs(page.fonts);
        if (changed < 0) return false;
        if (!changed) {
            brClamp(W(d), d->scroll);
            return true;
        }
    }
    return false;
}

/* A paint-only hover change should not lose a selection. Retain it only
 * when both endpoints still denote the same spans after the CSS pass. */
static Draw span(const Doc *d, Word pos) {
    Word i = pos >> 32;
    return i && i <= d->length ? page.draws[i-1] : (Draw){0};
}

static bool same_span(Draw a, Draw b) {
    return a.node == b.node && a.kind == b.kind && a.data == b.data && a.len == b.len;
}

static bool restyle(Doc *d) {
    Word a = page.anchor, b = page.extent;
    Draw start = span(d, a), end = span(d, b);
    Match m = page.match;
    Draw first = span(d, m.start), last = span(d, m.stop);
    if (!reflow(d)) return false;
    if (same_span(start, span(d, a)) && same_span(end, span(d, b))) {
        page.anchor = a;
        page.extent = b;
    }
    if (same_span(first, span(d, m.start)) && same_span(last, span(d, m.stop))) page.match = m;
    return true;
}

static bool raster(Doc *d, Reply *r) {
    if (!brPaint(W(d))) return false;
    if (page.anchor && page.extent) brHighlight(W(d), page.anchor, page.extent);
    if (page.match.start) brMatch(W(d), page.match.start, page.match.stop);
    r->bytes = d->width * d->height * 4;
    return send_all(1, r, sizeof *r) && send_all(1, PTR(void, d->pixels), r->bytes);
}

static bool present(Doc *d, Reply *r) {
    r->top = d->scroll;
    r->bottom = d->bottom;
    Word link = brLink(d->hover);
    r->cursor = link ? (brEditable(link) ? 2 : 1) : 0;
    r->hovering = d->hover != 0;
    r->editing = brEditable(d->focus);
    r->button = d->focus && PTR(Node, d->focus)->display == 9;
    r->nodes = d->count;
    r->draws = d->length;
    label(r->title, sizeof r->title, STR(d->title));
    if (!*r->status && d->message) label(r->status, sizeof r->status, STR(d->message));
    /* Keep link previews, find results and the normal editing warning. */
    if (!*r->status && !r->editing && page.web) {
        if (page.basic)
            label(r->status, sizeof r->status, "Stylesheet limit reached. Using basic layout.");
        else if (page.missing_css)
            label(r->status, sizeof r->status, "HTTPS   /   Scripts off   /   Some styles unavailable");
    }
    if (!page.deferred) return raster(d, r);
    r->kind = STATE;
    return send_all(1, r, sizeof *r);
}

static bool action(Doc *d, Command cmd) {
    Reply r = {0};
    Word old_focus = d->focus, old_hover = d->hover;
    bool layout = false;
    const char *s = (const char *)page.bytes;
    if (cmd.len >= URL_CAP || !receive(0, page.bytes, cmd.len)) return false;
    page.bytes[cmd.len] = 0;
    switch (cmd.op) {
    case DUMP: return inspect(d);
    case OBSERVE: return page.deferred && observe(d, cmd.a, &page.match);
    case FORM_PLAN: return page.deferred && form_hints(d);
    case CAPTURE: {
        if (!page.deferred) return false;
        d->pixels = W(malloc(d->width * d->height * 4));
        if (!d->pixels) return false;
        bool ok = raster(d, &r);
        free(PTR(void, d->pixels));
        d->pixels = 0;
        return ok;
    }
    case COPY_TEXT: {
        const char *text = (char *)page.bytes;
        r.kind = TEXT_REPLY;
        if (!cmd.a) {
            r.bytes = brSelected(W(d), page.anchor, page.extent, W(text), CLIP_CAP);
        } else if (brEditable(d->focus)) {
            text = STR(PTR(Node, d->focus)->value);
            Word n = brLen(W(text));
            if (n < CLIP_CAP) r.bytes = n;
        }
        return r.bytes < CLIP_CAP && send_all(1, &r, sizeof r) && send_all(1, text, r.bytes);
    }
    case ALL_TEXT: case PICK_TEXT: d->focus = d->hover = 0; break;
    case EXTEND_TEXT: {
        Word at = brPick(W(d), cmd.a, cmd.b);
        if (at && page.anchor) page.extent = at;
        break;
    }
    case CLEAR_TEXT: page.anchor = page.extent = 0; break;
    case LINK_AT:
        brLinkRef(W(d), brHit(W(d), cmd.a, cmd.b), W(r.target));
        break;
    case RESIZE:
        if (!resize_page(d, cmd.a, cmd.b)) return false;
        layout = true;
        break;
    case TAB:
        page.anchor = page.extent = 0;
        brTab(W(d), cmd.a);
        layout = brPanFocus(d->focus);
        break;
    case PAN_LEFT: case PAN_RIGHT:
        layout = brPan(W(d), cmd.a, cmd.b, cmd.op == PAN_LEFT);
        break;
    case SCROLL: brScroll(W(d), cmd.a); break;
    case FRAGMENT:
        if (!*s) brScroll(W(d), 0);
        else brAnchor(W(d), W(s));
        break;
    case HOVER: {
        Word hit = brHover(W(d), cmd.a, cmd.b);
        if (d->hover == hit) {
            r.kind = UNCHANGED;
            return send_all(1, &r, sizeof r);
        }
        d->hover = hit;
        label(r.status, sizeof r.status, STR(brHref(brLink(hit))));
        break;
    }
    case CLICK_REF: case FOCUS_REF: case FILL_REF: {
        if (!page.deferred) return false;
        Draw *draw = reference_draw(d, cmd.a);
        Word node = draw ? brFocusable(W(draw)) : 0;
        if (!node || (cmd.op == FILL_REF && !brEditable(node))) {
            r.kind = REFUSED;
            return send_all(1, &r, sizeof r);
        }
        page.anchor = page.extent = 0;
        brReveal(W(d), W(draw));
        d->focus = node;
        if (cmd.op == FOCUS_REF) { layout = brPanFocus(node); break; }
        if (cmd.op == FILL_REF) {
            layout = brEdit(W(d), W(s), cmd.len, 2);
            break;
        }
        goto activate;
    }
    case CLICK:
        page.anchor = page.extent = 0;
        d->focus = brHit(W(d), cmd.a, cmd.b);
        /* fall through */
    case ACTIVATE:
    activate: {
        Word flags = brActivate(W(d), cmd.op != ACTIVATE, page.web, W(r.target));
        layout = flags & 1;
        r.submission = !!(flags & 2);
        break;
    }
    case REPLACE: case INSERT: case ERASE:
        layout = brEdit(W(d), W(s), cmd.len, cmd.op == ERASE ? 1 : cmd.op == REPLACE ? 2 : 0);
        break;
    case FIND: d->hover = 0; break;
    default: return false;
    }
    if (layout) {
        d->hover = 0;
        if (!reflow(d)) return false;
    } else if (brRestyle(W(d), old_focus, old_hover) && !restyle(d)) return false;
    /* Resolve retained indices against the new geometry, not stale styles. */
    if (cmd.op == PICK_TEXT) page.anchor = page.extent = brPick(W(d), cmd.a, cmd.b);
    if (cmd.op == ALL_TEXT) { page.anchor = 1; page.extent = UINT64_MAX; }
    if (cmd.op == FIND) {
        Word work[272];
        if (cmd.b) s = page.query;
        Word cursor = cmd.a && !strcmp(s, page.query) ? page.match.start : 0;
        if (!cmd.b) label(page.query, sizeof page.query, s);
        brFind(W(d), W(s), cursor, cmd.a == 2, W(&page.match), W(work));
        if (*s && !page.match.start) label(r.status, MAX_TITLE, "No match");
        if (page.match.start)
            snprintf(r.status, MAX_TITLE, "%lu of %lu", page.match.current, page.match.count);
    }
    return !d->error && present(d, &r);
}

int renderer(void) {
    Doc *d = &page.doc;
    *d = (Doc){.nodes = W(page.nodes), .cap = sizeof page.nodes / sizeof(Node),
               .pool = W(page.pool), .limit = sizeof page.pool,
               .draws = W(page.draws), .capacity = sizeof page.draws / sizeof(Draw),
               .rules = W(page.rules), .maxRules = sizeof page.rules, .sheet = W(page.sheets),
               .work = W(page.work), .state = W(page.state), .crops = W(page.crops)};
    page.fonts = open_fonts(d);
    if (!page.fonts) { fail("Install the Liberation Sans and Mono fonts"); return 1; }
    bool limited;
    if (!restrict_renderer(&limited)) { fail("Cannot isolate the renderer"); return 1; }
    Command cmd;
    Reply initial = {0};
    if (!receive(0, &cmd, sizeof cmd)) goto error;
    page.deferred = (cmd.op & DEFER_PAINT) != 0;
    cmd.op &= ~DEFER_PAINT;
    if ((cmd.op != OPEN && (cmd.op != WEB_DOCUMENT || !limited)) ||
        !open_document(d, cmd) || !reflow(d) || !present(d, &initial)) goto error;
    while (receive(0, &cmd, sizeof cmd)) if (!action(d, cmd)) goto error;
    return 0;
error: {
        static const char *errors[] = {"Cannot render page", "Document memory limit",
            "HTML limit exceeded", "Stylesheet limit exceeded", "Layout limit exceeded",
            "Font atlas limit exceeded"};
        fail(errors[d->error <= 5 ? d->error : 0]);
        return 1;
    }
}
