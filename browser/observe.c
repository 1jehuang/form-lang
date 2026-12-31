/* Isolated renderer: project the retained runs, not the source DOM. No
 * scripts, layout, pixel reads or transport requests during observation. */
#include "agent.h"
#include <string.h>

/* One-based, like Form's selection positions. A wrapped anchor may own
 * many runs and a label may enclose its control. */
typedef struct { unsigned first, last; } Span;

static Word owner(const Draw *r) {
    Word link = brLink(r->node);
    return link && !brEq(PTR(Node, link)->name, W("label")) ? link : 0;
}

Draw *reference_draw(const Doc *d, unsigned node) {
    if (!node || node >= d->count) return NULL;
    Word target = W(PTR(Node, d->nodes) + node);
    Draw *list = PTR(Draw, d->draws);
    for (Word i = 0; i < d->length; ++i)
        if (owner(list + i) == target) return list + i;
    return NULL;
}

static void field(Control *c, char *out, size_t cap, Word src, Word len) {
    if (!src) return;
    if (len >= cap) {
        c->state |= TRUNCATED;
        len = cap - 1;
        while (len && (STR(src)[len] & 0xc0) == 0x80) --len;
    }
    memcpy(out, STR(src), len);
    out[len] = 0;
}

static void caption(Control *c, Word src) {
    if (!*c->label && src) field(c, c->label, sizeof c->label, src, brLen(src));
}

static void text_label(const Doc *d, Control *c, Span span) {
    Word len = brSelected(W(d), (Word)span.first << 32, (Word)(span.last + 1) << 32,
                          W(c->label), sizeof c->label);
    if (len >= sizeof c->label - 4) c->state |= TRUNCATED;
}

/* Only resolve a plausible association, not every label against the whole
 * document. Let the same Form procedure as a pointer hit break ties. */
static void associated(const Doc *d, Control *c, const Span *spans, Word id) {
    Node *nodes = PTR(Node, d->nodes), *control = nodes + c->node;
    for (unsigned i = 0; i < d->count; ++i) {
        Node *n = nodes + i;
        if (!spans[i].first || !brEq(n->name, W("label"))) continue;
        Word key = brAttr(W(n), W("for"));
        if (key) {
            if (!id || !brEq(key, id)) continue;
        } else {
            Word p = control->parent;
            while (p && p != W(n)) p = PTR(Node, p)->parent;
            if (!p) continue;
        }
        if (baLabeled(W(d), W(n)) == W(control)) text_label(d, c, spans[i]);
        return;
    }
}

static void describe(const Doc *d, Control *c, const Span *spans) {
    Node *n = PTR(Node, d->nodes) + c->node;
    Span span = spans[c->node];
    Draw *list = PTR(Draw, d->draws);
    Word href = brHref(W(n)), id = brAttr(W(n), W("id")), name = brAttr(W(n), W("name"));
    c->role = href ? LINK : n->choice >= 6 ? RADIO : n->choice ? CHECKBOX :
              n->display == 10 ? TEXTBOX : BUTTON;
    if (!brFocusable(W(list + span.first - 1))) c->state |= DISABLED;
    if (brEditable(W(n))) c->state |= EDITABLE;
    if (brAttr(W(n), W("required"))) c->state |= REQUIRED;
    if (d->focus == W(n)) c->state |= FOCUSED;
    if (n->choice & 1) c->state |= CHECKED;
    Word expanded = brAttr(W(n), W("aria-expanded"));
    if (brSame(expanded, W("true"))) c->state |= EXPANDED;
    if (brSame(expanded, W("false"))) c->state |= COLLAPSED;
    c->x = n->x; c->y = n->y; c->w = n->w; c->h = n->h;
    field(c, c->id, sizeof c->id, id, brLen(id));
    field(c, c->name, sizeof c->name, name, brLen(name));
    Word value = href ? href : n->value;
    field(c, c->value, sizeof c->value, value, brLen(value));
    caption(c, brAttr(W(n), W("aria-label")));
    if (!*c->label && href) text_label(d, c, span);
    if (!*c->label && !href) associated(d, c, spans, id);
    /* Form excludes widget runs from selected text. Read the actual button
     * caption or linked image alternative, never a text field's contents. */
    if (c->role == BUTTON || href) {
        for (unsigned i = span.first - 1; !*c->label && i < span.last; ++i) {
            Draw *r = list + i;
            if (owner(r) != W(n)) continue;
            if (r->kind == 2 && PTR(Node, r->node)->ink <= 0xffffff)
                field(c, c->label, sizeof c->label, r->data, r->len);
            if (r->kind == 3) caption(c, brAttr(r->node, W("alt")));
        }
    }
    caption(c, brAttr(W(n), W("placeholder")));
    caption(c, brAttr(W(n), W("title")));
    caption(c, name);
    caption(c, id);
}

bool observe(const Doc *d, unsigned offset, const Match *match) {
    Observation out = {.current = match->current, .matches = match->count};
    Span spans[NODE_CAP] = {0};
    Draw *list = PTR(Draw, d->draws);
    if (d->count > NODE_CAP) return false;
    for (unsigned i = 0; i < d->length; ++i) {
        Draw *r = list + i;
        Word link = brLink(r->node);
        Span *s = link ? spans + (link - d->nodes) / sizeof(Node) : NULL;
        if (s) {
            if (!s->first) s->first = i + 1;
            s->last = i + 1;
        }
        /* A wrapped link's first run may be above the viewport. */
        if (offset == VIEWPORT_START && (link || r->kind == 2) && r->y + r->h > d->scroll)
            offset = s ? s->first - 1 : i;
    }
    if (offset > d->length) offset = d->length;
    out.offset = offset;
    size_t room = sizeof out.text;
    unsigned i = offset;
    for (; i < d->length; ++i) {
        Draw *r = list + i;
        Word link = owner(r);
        unsigned node = link ? (link - d->nodes) / sizeof(Node) : 0;
        bool control = node && spans[node].first == i + 1;
        if (control && out.count == CONTROL_CAP) break;
        /* Reserve one possible collapsed space or line break per text run.
         * Always advance even for a single overlong, unwrapped run. */
        Node *n = PTR(Node, r->node);
        if (r->kind == 2 && n->display != 9 && n->display != 10 && n->ink <= 0xffffff) {
            if (r->len + 1 > room) {
                if (i != offset) break;
                out.truncated = 1;
                room = 0;
            } else room -= r->len + 1;
        }
        if (control) {
            Control *c = &out.controls[out.count++];
            c->node = node;
            describe(d, c, spans);
        }
    }
    if (i < d->length) out.next = i;
    brSelected(W(d), (Word)(offset + 1) << 32, (Word)(i + 1) << 32, W(out.text), sizeof out.text);
    Reply reply = {.kind = OBSERVATION,
                   .bytes = offsetof(Observation, controls) + out.count * sizeof(Control)};
    return send_all(1, &reply, sizeof reply) && send_all(1, &out, reply.bytes);
}
