/* One persistent tab over inherited stdin/stdout. No socket listener, file
 * paths, process commands, dumps, or clipboard access in this protocol. */
#include "session.h"
#include <arpa/inet.h>
#include <limits.h>
#include <png.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

bool mobile_dimensions(const char *spec, unsigned *w, unsigned *h) {
    return pair(spec, w, h, 'x') && *w <= 1024 && *h <= 1280;
}

static bool scroll_to(Page *p, unsigned top) {
    return p->info.top == top ||
        (event(p, (Command){SCROLL, top, 0, 0}, NULL) && p->info.top == top);
}

/* Paint at most one screen either side of the visible page. Use Form scroll,
 * NOT a taller layout viewport (which would change vh and media queries).
 * Short final screens overlap the middle. Restore the tab before replying. */
static bool paint_strip(Page *p, uint32_t *pixels, unsigned first, unsigned rows) {
    unsigned top = p->info.top, bottom = p->info.bottom;
    size_t bytes = (size_t)p->w * p->h * 4;
    memcpy(pixels + (size_t)(top - first) * p->w, p->pixels, bytes);
    unsigned offsets[] = {first, first + rows - p->h};
    for (size_t i = 0; i < 2; ++i) {
        unsigned at = offsets[i];
        if (at == top) continue;
        if (!scroll_to(p, at) || p->info.bottom != bottom) return false;
        memcpy(pixels + (size_t)(at - first) * p->w, p->pixels, bytes);
    }
    if (!scroll_to(p, top) || p->info.bottom != bottom) return false;
    for (size_t i = 0; i < (size_t)rows * p->w; ++i) pixels[i] |= 0xff000000;
    return true;
}

static bool frame(Driver *d) {
    Page *p = d->tab.page;
    Reply info = p->info;
    unsigned top = info.top, h = p->h, bottom = info.bottom;
    unsigned first = top > h ? top - h : 0;
    uint64_t end = (uint64_t)top + 2 * h;
    if (end > bottom) end = bottom;
    if (end < h) end = h;
    if (top && (uint64_t)top + h > bottom) return false;
    unsigned rows = end - first;
    size_t count = (size_t)rows * p->w;
    uint32_t *pixels = malloc(count * sizeof *pixels);
    if (!pixels) return false;
    png_image image = {.version = PNG_IMAGE_VERSION, .width = p->w, .height = rows,
                       .format = PNG_FORMAT_BGRA, .flags = PNG_IMAGE_FLAG_FAST};
    size_t n = PNG_IMAGE_PNG_SIZE_MAX(image);
    unsigned char *png = malloc(n);
    bool ok = png && paint_strip(p, pixels, first, rows) &&
              png_image_write_to_memory(&image, png, &n, 0, pixels, 0, NULL) && n <= 16u << 20;
    free(pixels);
    png_image_free(&image);
    if (ok) {
        Word nav = W(d->tab.history);
        unsigned flags = (brPeek(nav, BACK) ? 1 : 0) | (brPeek(nav, FORWARD) ? 2 : 0) |
                         (info.editing ? 4 : 0) | (*d->error ? 8 : 0);
        const char *status = *d->error ? d->error : info.status;
        size_t a = strlen(p->url), b = strlen(info.title), c = strlen(status);
        uint32_t header[] = {flags, p->w, h, top, bottom, first, rows, a, b, c, n};
        for (size_t i = 0; i < sizeof header / sizeof *header; ++i) header[i] = htonl(header[i]);
        ok = send_all(1, "FMB1", 4) && send_all(1, header, sizeof header) &&
             send_all(1, p->url, a) && send_all(1, info.title, b) &&
             send_all(1, status, c) && send_all(1, png, n);
    }
    free(png);
    return ok;
}

static bool start(Driver *d, const char *home, char *line) {
    if (strncmp(line, "start:", 6)) return false;
    char *url = strchr(line, ' ');
    if (url) *url++ = 0;
    if (!mobile_dimensions(line + 6, &d->w, &d->h)) return false;
    if (!url) return visit(d, VISIT, home);
    if (strncasecmp(url, "https://", 8) || strlen(url) >= URL_CAP) return false;
    if (visit(d, VISIT, url)) return true;
    /* Keep the address bar usable even if the first request failed. */
    char error[MAX_TITLE];
    label(error, sizeof error, *d->error ? d->error : "Page unavailable");
    if (!visit(d, VISIT, home)) return false;
    label(d->error, sizeof d->error, error);
    return true;
}

/* Every event includes the exact displayed scroll offset. A tap on a
 * prefetched row must hit the same document pixel, even before a refill. */
static bool action(Driver *d, const char *line) {
    if (*line < '0' || *line > '9') return false;
    char *tail;
    unsigned long top = strtoul(line, &tail, 10);
    if (top > UINT_MAX || *tail != ' ') return false;
    const char *cmd = tail + 1;
    Page *p = d->tab.page;
    unsigned a, b;
    bool allowed = !strcmp(cmd, "scroll") || !strcmp(cmd, "back") || !strcmp(cmd, "forward") ||
        !strcmp(cmd, "reload") || !strcmp(cmd, "find-next") || !strcmp(cmd, "find-prev") ||
        (!strncmp(cmd, "find:", 5) && strlen(cmd + 5) <= 128) ||
        (!strncasecmp(cmd, "open:https://", 13) && !strncmp(cmd, "open:", 5) && strlen(cmd + 5) < URL_CAP) ||
        (!strncmp(cmd, "resize:", 7) && mobile_dimensions(cmd + 7, &a, &b)) ||
        (!strncmp(cmd, "click:", 6) && pair(cmd + 6, &a, &b, ',') && a < p->w && b < p->h) ||
        (p->info.editing && (!strcmp(cmd, "enter") ||
                             (!strncmp(cmd, "replace:", 8) && strlen(cmd + 8) < URL_CAP)));
    if (!allowed || (top && (uint64_t)top + p->h > p->info.bottom)) return false;
    if (!scroll_to(p, top)) return false;
    if (!strcmp(cmd, "scroll") || step(d, cmd)) return true;
    /* A rejected visit leaves the old page and forward branch intact. A
     * stopped renderer, unlike a navigation error, ends the connection. */
    return *d->error != 0;
}

int mobile_session(Driver *d, const char *home) {
    char line[URL_CAP + 48];
    for (;;) {
        alarm(300);
        size_t n = 0;
        int c;
        while ((c = getchar()) != '\n') {
            if (c == EOF) return !n && feof(stdin) ? 0 : 1;
            if (c < 32 || c == 127 || n == sizeof line - 1) return 1;
            line[n++] = c;
        }
        line[n] = 0;
        alarm(45);
        d->error[0] = 0;
        /* Negotiate once, before opening the tab. No attaching to another
         * client, changing the bundled root, or switching a running view. */
        if (!d->tab.page && !strncmp(line, "agent:", 6)) {
            if (!mobile_dimensions(line + 6, &d->w, &d->h)) return 1;
            d->agent = true;
            return agent_session(d, home);
        }
        if (!(d->tab.page ? action(d, line) : start(d, home, line)) || !frame(d)) return 1;
    }
}
