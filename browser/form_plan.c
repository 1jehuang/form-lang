/* Advisory inventory of a public document, NOT a fill API. Keep page strings,
 * field values, DOM pointers and action references out of this IPC type. The
 * private reviewer must independently check the live form and its destination. */
#include "agent.h"
#include <string.h>
#include <strings.h>

#define PLAN_CAP 64u
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))

typedef struct { const char *token, *kind; } Hint;
/* A NULL kind is the canonical HTML autocomplete token. Other spellings
 * are accepted only on name, never as a fallback for an unknown hint. */
static const Hint hints[] = {
    {"name", NULL}, {"given-name", NULL}, {"additional-name", NULL}, {"family-name", NULL},
    {"email", NULL}, {"tel", NULL}, {"bday", NULL}, {"organization", NULL},
    {"street-address", NULL}, {"address-line1", NULL}, {"address-line2", NULL},
    {"address-level2", NULL}, {"address-level1", NULL}, {"postal-code", NULL},
    {"country-name", NULL},
    {"first_name", "given-name"}, {"firstname", "given-name"}, {"first-name", "given-name"},
    {"last_name", "family-name"}, {"lastname", "family-name"}, {"last-name", "family-name"},
    {"middle_name", "additional-name"}, {"middlename", "additional-name"},
    {"full_name", "name"}, {"fullname", "name"}, {"phone", "tel"}, {"dob", "bday"},
    {"address1", "address-line1"}, {"address2", "address-line2"},
    {"city", "address-level2"}, {"state", "address-level1"},
    {"zip", "postal-code"}, {"zipcode", "postal-code"}, {"postal_code", "postal-code"},
};

enum Source { AUTOCOMPLETE, NAME, TYPE };
static const char *const sources[] = {"autocomplete", "name", "type"};
typedef struct { unsigned input, hint, source, post, required; } Field;
typedef struct { unsigned count, truncated; Field fields[PLAN_CAP]; } Plan;

static const char *attr(const Node *n, const char *key) {
    return STR(brAttr(W(n), W(key)));
}

static const Node *owner(const Doc *d, const Node *n) {
    const Node *form = NULL;
    for (const Node *p = n; p && W(p) != d->root; p = PTR(Node, p->parent)) {
        if (p->hidden || (p != n && !p->display) || attr(p, "hidden") || attr(p, "inert") ||
            attr(p, "disabled") || brSame(W(attr(p, "aria-hidden")), W("true"))) return NULL;
        if (brEq(p->name, W("form"))) {
            if (form || brSame(W(attr(p, "autocomplete")), W("off"))) return NULL;
            form = p;
        }
    }
    return form;
}

static bool classify(const Node *n, Field *field) {
    const char *type = attr(n, "type"), *name = attr(n, "name"), *ac = attr(n, "autocomplete");
    if (!name || !*name || attr(n, "form") || attr(n, "readonly")) return false;
    bool text = !type || !*type || !strcasecmp(type, "text");
    if (text ? !brEditable(W(n)) : (strcasecmp(type, "email") && strcasecmp(type, "tel") &&
                                    strcasecmp(type, "date"))) return false;
    const char *token = name;
    field->source = NAME;
    if (ac && *ac && strcasecmp(ac, "on")) {
        field->source = AUTOCOMPLETE;
        token = !strncasecmp(ac, "shipping ", 9) ? ac + 9 :
                !strncasecmp(ac, "billing ", 8) ? ac + 8 : ac;
    } else if (!text && strcasecmp(type, "date")) {
        field->source = TYPE;
        token = type;
    }
    for (unsigned i = 0; i < COUNT(hints); ++i) {
        if (field->source != NAME && hints[i].kind) continue;
        if (strcasecmp(token, hints[i].token)) continue;
        const char *kind = hints[i].kind ? hints[i].kind : hints[i].token;
        if (!text && (strcasecmp(type, "date") ? strcasecmp(type, kind) : strcmp(kind, "bday")))
            return false;
        field->hint = i;
        return true;
    }
    return false;
}

bool form_hints(const Doc *d) {
    if (d->count > NODE_CAP) return false;
    Plan plan = {0};
    unsigned input = 0;
    for (Word i = 0; i < d->count; ++i) {
        Node *n = PTR(Node, d->nodes) + i;
        if (!brEq(n->name, W("input"))) continue;
        Field field = {.input = input++}; /* includes skipped controls */
        if (!classify(n, &field)) continue;
        const Node *form = owner(d, n);
        if (!form) continue;
        if (plan.count == PLAN_CAP) { plan.truncated = 1; break; }
        field.post = brSame(W(attr(form, "method")), W("post"));
        field.required = attr(n, "required") != NULL;
        plan.fields[plan.count++] = field;
    }
    Reply r = {.kind = FORM_HINTS, .bytes = sizeof plan};
    return send_all(1, &r, sizeof r) && send_all(1, &plan, sizeof plan);
}

static const char *boolean(unsigned value) { return value ? "true" : "false"; }

bool print_form_plan(Page *p, unsigned revision) {
    Command cmd = {.op = FORM_PLAN};
    Reply r;
    Plan plan;
    if (!send_all(p->fd, &cmd, sizeof cmd) || !receive(p->fd, &r, sizeof r) ||
        r.kind != FORM_HINTS || r.bytes != sizeof plan || !receive(p->fd, &plan, sizeof plan) ||
        plan.count > PLAN_CAP || plan.truncated > 1) return false;
    for (unsigned i = 0; i < plan.count; ++i) {
        Field f = plan.fields[i];
        if (f.input >= NODE_CAP || f.input >= p->info.nodes || (i && f.input <= plan.fields[i-1].input) ||
            f.hint >= COUNT(hints) || f.source >= COUNT(sources) || f.post > 1 || f.required > 1)
            return false;
    }
    printf("{\"schema\":\"form.plan.v1\",\"ok\":true,\"revision\":%u,\"truncated\":%s,\"fields\":[",
           revision, boolean(plan.truncated));
    for (unsigned i = 0; i < plan.count; ++i) {
        Field f = plan.fields[i];
        Hint h = hints[f.hint];
        printf("%s{\"input\":%u,\"kind\":\"%s\",\"by\":\"%s\",\"token\":\"%s\",\"post\":%s,\"required\":%s}",
               i ? "," : "", f.input, h.kind ? h.kind : h.token, sources[f.source], h.token,
               boolean(f.post), boolean(f.required));
    }
    puts("]}");
    return !ferror(stdout) && !fflush(stdout);
}
