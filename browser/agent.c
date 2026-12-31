/* One synchronous agent per inherited stream. Page strings are data. The
 * trusted parent owns all framing, revision numbers and navigation. */
#include "agent.h"
#include "session.h"
#include <limits.h>
#include <png.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct {
    unsigned revision;
    bool issued[NODE_CAP];
} Agent;

static const char *boolean(bool b) { return b ? "true" : "false"; }

/* Bound every string received from the isolated process, even if it is not
 * terminated. Never forward a renderer-provided JSON fragment. */
#define STRING(s) json_quote(stdout, W(s), strnlen((s), sizeof(s)))

static void failure_details(const Driver *d) {
    fputs(",\"message\":", stdout);
    STRING(d->error);
    if (d->http_failure) printf(",\"http_status\":%u", d->http_failure);
}

static bool error_reply(unsigned revision, const char *code, const Driver *failure) {
    printf("{\"ok\":false,\"revision\":%u,\"error\":\"%s\"", revision, code);
    if (failure) failure_details(failure);
    puts("}");
    return !ferror(stdout) && !fflush(stdout);
}

static void control(Agent *a, const Control *c) {
    static const char *const roles[] = {"link", "button", "textbox", "checkbox", "radio"};
    printf("{\"role\":\"%s\",\"label\":", roles[c->role]);
    STRING(c->label);
    if (c->state & DISABLED) fputs(",\"disabled\":true", stdout);
    else {
        printf(",\"ref\":\"%u:%u\"", a->revision, c->node);
        a->issued[c->node] = true;
    }
    if (*c->id) { fputs(",\"id\":", stdout); STRING(c->id); }
    if (*c->name) { fputs(",\"name\":", stdout); STRING(c->name); }
    if (c->role != BUTTON || *c->value) {
        fputs(c->role == LINK ? ",\"href\":" : ",\"value\":", stdout);
        STRING(c->value);
    }
    if (c->role == TEXTBOX) printf(",\"editable\":%s", boolean(c->state & EDITABLE));
    if (c->role == CHECKBOX || c->role == RADIO)
        printf(",\"checked\":%s", boolean(c->state & CHECKED));
    if (c->state & (EXPANDED | COLLAPSED)) printf(",\"expanded\":%s", boolean(c->state & EXPANDED));
    if (c->state & FOCUSED) fputs(",\"focused\":true", stdout);
    if (c->state & REQUIRED) fputs(",\"required\":true", stdout);
    if (c->state & TRUNCATED) fputs(",\"truncated\":true", stdout);
    printf(",\"box\":[%u,%u,%u,%u]}", c->x, c->y, c->w, c->h);
}

static bool report(Agent *a, Driver *d, unsigned offset) {
    Page *p = d->tab.page;
    Command cmd = {.op = OBSERVE, .a = offset};
    Reply r;
    Observation o;
    size_t header = offsetof(Observation, controls);
    if (!send_all(p->fd, &cmd, sizeof cmd) || !receive(p->fd, &r, sizeof r) ||
        r.kind != OBSERVATION || r.bytes < header || r.bytes > sizeof o ||
        !receive(p->fd, &o, r.bytes) || o.count > CONTROL_CAP ||
        r.bytes != header + o.count * sizeof(Control) || o.offset > p->info.draws ||
        (o.next && (o.next <= o.offset || o.next >= p->info.draws))) return false;
    for (unsigned i = 0; i < o.count; ++i) {
        const Control *c = &o.controls[i];
        if (!c->node || c->node >= NODE_CAP || c->node >= p->info.nodes || c->role > RADIO)
            return false;
    }
    Word nav = W(d->tab.history);
    printf("{\"ok\":%s,\"revision\":%u,\"url\":", boolean(!*d->error), a->revision);
    STRING(p->url);
    fputs(",\"title\":", stdout); STRING(p->info.title);
    fputs(",\"status\":", stdout); STRING(p->info.status);
    if (*d->error) {
        fputs(",\"error\":\"navigation_failed\"", stdout);
        failure_details(d);
    }
    printf(",\"back\":%s,\"forward\":%s,\"width\":%u,\"height\":%u,\"scroll\":%u,\"bottom\":%u,"
           "\"offset\":%u,\"next\":", boolean(brPeek(nav, BACK)), boolean(brPeek(nav, FORWARD)),
           p->w, p->h, p->info.top, p->info.bottom, o.offset);
    if (o.next) printf("%u", o.next);
    else fputs("null", stdout);
    if (o.truncated) fputs(",\"truncated\":true", stdout);
    if (o.matches) printf(",\"match\":%u,\"matches\":%u", o.current, o.matches);
    fputs(",\"text\":", stdout); STRING(o.text);
    fputs(",\"controls\":[", stdout);
    for (unsigned i = 0; i < o.count; ++i) {
        if (i) putchar(',');
        control(a, o.controls + i);
    }
    puts("]}");
    return !ferror(stdout) && !fflush(stdout);
}

static bool screenshot(Page *p, unsigned revision) {
    if (!event(p, (Command){.op = CAPTURE}, NULL)) return false;
    png_image image = {.version = PNG_IMAGE_VERSION, .width = p->w, .height = p->h,
                       .format = PNG_FORMAT_BGRA, .flags = PNG_IMAGE_FLAG_FAST};
    for (size_t i = 0; i < (size_t)p->w * p->h; ++i) p->pixels[i] |= 0xff000000;
    size_t n = PNG_IMAGE_PNG_SIZE_MAX(image);
    unsigned char *png = malloc(n);
    bool ok = png && png_image_write_to_memory(&image, png, &n, 0, p->pixels, 0, NULL);
    png_image_free(&image);
    free(p->pixels);
    p->pixels = NULL;
    if (ok) {
        printf("{\"ok\":true,\"revision\":%u,\"width\":%u,\"height\":%u,\"png_bytes\":%zu}\n",
               revision, p->w, p->h, n);
        ok = !ferror(stdout) && !fflush(stdout) && send_all(1, png, n);
    }
    free(png);
    return ok;
}

static bool selection(Page *p, unsigned revision) {
    char text[CLIP_CAP];
    if (!copy_selection(p, false, text)) return false;
    printf("{\"ok\":true,\"revision\":%u,\"selection\":", revision);
    STRING(text);
    puts("}");
    return !ferror(stdout) && !fflush(stdout);
}

static bool action(Agent *a, Driver *d, char *line) {
    Page *p = d->tab.page;
    unsigned rev = a->revision;
    d->error[0] = 0;
    d->acted = false;
    if (!strcmp(line, "screenshot")) return screenshot(p, rev);
    if (!strcmp(line, "selection")) return selection(p, rev);
    if (!strcmp(line, "form-plan")) return print_form_plan(p, rev);
    if (!strcmp(line, "observe")) return report(a, d, 0);
    if (!strcmp(line, "observe viewport")) return report(a, d, VIEWPORT_START);
    if (!strncmp(line, "observe ", 8)) {
        char *end;
        unsigned long n = strtoul(line + 8, &end, 10);
        if (line[8] < '0' || line[8] > '9' || *end || n > p->info.draws)
            return error_reply(rev, "invalid_offset", NULL);
        return report(a, d, n);
    }
    if (rev == UINT_MAX) return false; /* never reuse a generation */
    bool ok;
    if (!strncmp(line, "click ", 6) || !strncmp(line, "focus ", 6) || !strncmp(line, "fill ", 5)) {
        Command cmd = {.op = *line == 'c' ? CLICK_REF : line[1] == 'o' ? FOCUS_REF : FILL_REF};
        char *ref = strchr(line, ' ') + 1;
        char *value = NULL;
        if (cmd.op == FILL_REF) {
            value = strchr(ref, ' ');
            if (!value || strlen(value + 1) >= URL_CAP) return error_reply(rev, "invalid_fill", NULL);
            *value++ = 0;
            cmd.len = strlen(value);
        }
        unsigned issued;
        if (!pair(ref, &issued, &cmd.a, ':')) return error_reply(rev, "invalid_ref", NULL);
        if (issued != rev) return error_reply(rev, "stale_ref", NULL);
        if (cmd.a >= NODE_CAP || !a->issued[cmd.a]) return error_reply(rev, "unknown_ref", NULL);
        ok = dispatch(d, cmd, value);
        if (!ok && d->tab.page->refused) return error_reply(rev, "action_not_allowed", NULL);
    } else {
        /* The pinned Mobile channel keeps its smaller viewport and public
         * address restrictions. It never accepts a local root or filename. */
        if (d->mobile) {
            unsigned w, h;
            if ((!strncmp(line, "resize:", 7) && !mobile_dimensions(line + 7, &w, &h)) ||
                (!strncmp(line, "open:", 5) && strncasecmp(line + 5, "https://", 8)))
                return error_reply(rev, "invalid_command", NULL);
        }
        ok = step(d, line);
    }
    if (d->stopped) {
        error_reply(rev, "renderer_stopped", NULL);
        return false;
    }
    if (!ok && !*d->error) return error_reply(rev, "invalid_command", NULL);
    if (ok || d->acted) {
        ++a->revision;
        memset(a->issued, 0, sizeof a->issued);
    }
    return report(a, d, d->tab.page->info.top ? VIEWPORT_START : 0);
}

static bool valid_line(const char *line, size_t n) {
    Word p = W(line), stop = p + n;
    while (p < stop) {
        Word next = brUtf(p, stop);
        if ((unsigned)next < 32 || (unsigned)next == 127 || next == 0x10000fffdUL) return false;
        p += next >> 32;
    }
    return true;
}

int agent_session(Driver *d, const char *home) {
    Agent a = {.revision = 1};
    if (!visit(d, VISIT, home)) {
        error_reply(0, "navigation_failed", d);
        return 1;
    }
    if (!report(&a, d, 0)) return 1;
    for (;;) {
        if (d->mobile) alarm(300);
        char line[URL_CAP + 48];
        size_t n = 0;
        int ch;
        while ((ch = getchar()) != '\n') {
            if (ch == EOF) return !n && feof(stdin) ? 0 : 1;
            if (n == sizeof line - 1) return 1;
            line[n++] = ch;
        }
        line[n] = 0;
        if (d->mobile) alarm(45);
        if (!valid_line(line, n)) {
            if (!error_reply(a.revision, "invalid_line", NULL)) return 1;
            continue;
        }
        if (!strcmp(line, "quit")) return 0;
        if (!action(&a, d, line)) return 1;
    }
}
