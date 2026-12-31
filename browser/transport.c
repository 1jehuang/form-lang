#include "browser.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* The child has only blocking stdin/stdout. The parent bounds each request
 * independently of the page and never trusts a page-supplied pixel count. */
static bool transfer(int fd, void *data, size_t n, bool sending) {
    unsigned char *p = data;
    struct timespec start, now;
    if (fd > 1) clock_gettime(CLOCK_MONOTONIC, &start);
    while (n) {
        if (fd > 1) {
            clock_gettime(CLOCK_MONOTONIC, &now);
            if (now.tv_sec - start.tv_sec > 12) return false;
            struct pollfd port = {.fd = fd, .events = sending ? POLLOUT : POLLIN};
            int rc = poll(&port, 1, 1000);
            if (rc < 0 && errno != EINTR) return false;
            if (rc <= 0) continue;
        }
        ssize_t count = sending ? write(fd, p, n) : read(fd, p, n);
        if (count < 0 && (errno == EINTR || errno == EAGAIN)) continue;
        if (count <= 0) return false;
        n -= count;
        p += count;
    }
    return true;
}

bool send_all(int fd, const void *data, size_t n) { return transfer(fd, (void *)data, n, true); }
bool receive(int fd, void *data, size_t n) { return transfer(fd, data, n, false); }

void label(char *dst, size_t cap, const char *src) {
    size_t n = 0;
    for (; src && *src && n + 1 < cap; ++src) {
        unsigned char c = *src;
        dst[n++] = c < 32 || c == 127 ? ' ' : *src;
    }
    dst[n] = 0;
}

static bool spawn(Page *p) {
    int pair[2];
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, pair)) return false;
    pid_t pid = fork();
    if (pid == 0) {
        char *argv[] = {(char *)executable, "--renderer", NULL};
        char *env[] = {"LC_ALL=C", NULL};
        if (dup2(pair[1], 0) < 0 || dup2(pair[1], 1) < 0) _exit(125);
        close(pair[0]);
        close(pair[1]);
        execve(executable, argv, env);
        _exit(126);
    }
    close(pair[1]);
    if (pid < 0) { close(pair[0]); return false; }
    p->pid = pid;
    p->fd = pair[0];
    return fcntl(p->fd, F_SETFL, O_NONBLOCK) == 0;
}

void close_page(Page *p) {
    if (!p) return;
    if (p->pid > 0) {
        close(p->fd);
        kill(p->pid, SIGKILL);
        while (waitpid(p->pid, NULL, 0) == -1 && errno == EINTR) {}
    }
    free(p->pixels);
    free(p);
}

static bool subresource(Page *p, Access *access, Reply *req) {
    char url[URL_CAP], error[MAX_TITLE];
    Buffer b = {0};
    if (brResolve(W(p->url), W(req->target), W(url)) && brOrigin(W(p->url), W(url)))
        b = resource(access, url, req->kind, error);
    unsigned n = b.len;
    bool ok = send_all(p->fd, &n, sizeof n) && send_all(p->fd, b.data, n);
    free(b.data);
    return ok;
}

/* Only a user copy request or an explicit headless dump asks for text.
 * No renderer-initiated command can read or write the system clipboard. */
bool copy_selection(Page *p, bool field, char out[CLIP_CAP]) {
    Command cmd = {.op = COPY_TEXT, .a = field};
    Reply r;
    if (!send_all(p->fd, &cmd, sizeof cmd) || !receive(p->fd, &r, sizeof r) ||
        r.kind != TEXT_REPLY || r.bytes >= CLIP_CAP || !receive(p->fd, out, r.bytes)) return false;
    out[r.bytes] = 0;
    return true;
}

static bool transaction(Page *p, Command cmd, const void *data, Access *access) {
    Command request = cmd;
    if (access && p->deferred) request.op |= DEFER_PAINT;
    p->refused = false;
    if (!send_all(p->fd, &request, sizeof request) || !send_all(p->fd, data, cmd.len)) return false;
    /* OPEN is local only. Send just the virtual query, before any asset
     * requests. Never expose the host directory, path or fragment to JS. */
    if (cmd.op == OPEN) {
        char search[URL_CAP] = {0};
        if (!brSearch(W(p->url), W(search)) || !send_all(p->fd, search, sizeof search)) return false;
    }
    for (unsigned i = 0; i <= 23; ++i) {
        Reply r;
        if (!receive(p->fd, &r, sizeof r)) return false;
        r.target[URL_CAP - 1] = r.status[MAX_TITLE - 1] = r.title[MAX_TITLE - 1] = 0;
        if (r.kind == FAILURE) {
            label(p->info.status, MAX_TITLE, r.status);
            return false;
        }
        if (access && (r.kind == IMAGE || r.kind == STYLESHEET)) {
            if (!subresource(p, access, &r)) return false;
            continue;
        }
        if (cmd.op == DUMP) {
            if (r.kind != INSPECT || r.bytes > MAX_DUMP) return false;
            void *dump = malloc(r.bytes);
            bool ok = dump && receive(p->fd, dump, r.bytes) &&
                      print_inspection(p, dump, r.bytes);
            free(dump);
            return ok;
        }
        if (r.kind == UNCHANGED && cmd.op == HOVER) {
            p->info.target[0] = 0;
            p->updated = false;
            return true;
        }
        if (r.kind == REFUSED && p->deferred && !r.bytes &&
            (cmd.op == CLICK_REF || cmd.op == FOCUS_REF || cmd.op == FILL_REF)) {
            p->refused = true;
            return true;
        }
        bool resize = cmd.op == RESIZE || access;
        unsigned width = resize ? cmd.a : p->w, height = resize ? cmd.b : p->h;
        if (width < MIN_WIDTH || width > MAX_WIDTH || height < MIN_HEIGHT || height > MAX_HEIGHT)
            return false;
        if (p->deferred && cmd.op != CAPTURE) {
            if (r.kind != STATE || r.bytes) return false;
        } else {
            if (r.kind != FRAME || r.bytes != width * height * 4) return false;
            if (resize || cmd.op == CAPTURE) {
                uint32_t *ptr = realloc(p->pixels, r.bytes);
                if (!ptr) return false;
                p->pixels = ptr;
            }
            if (!receive(p->fd, p->pixels, r.bytes)) return false;
            /* Reading pixels must not replace status, focus or a find result. */
            if (cmd.op == CAPTURE) return true;
        }
        p->w = width;
        p->h = height;
        if (cmd.op != ACTIVATE && cmd.op != CLICK && cmd.op != CLICK_REF && cmd.op != LINK_AT)
            r.target[0] = 0;
        else if (r.submission) {
            char resolved[URL_CAP];
            if (!brFormTarget(W(p->url), W(r.target), W(resolved))) {
                r.target[0] = 0;
                label(r.status, MAX_TITLE, "Blocked form: invalid or cross-origin action");
            } else strcpy(r.target, resolved);
        }
        p->info = r;
        p->updated = true;
        return true;
    }
    return false;
}

bool event(Page *page, Command cmd, const void *data) {
    return transaction(page, cmd, data, NULL);
}

Page *load_page(Access *access, const char *url, unsigned w, unsigned h, char *error) {
    Page *p = calloc(1, sizeof *p);
    if (!p) { label(error, MAX_TITLE, "Out of memory"); return NULL; }
    p->deferred = access->deferred;
    label(p->url, sizeof p->url, url);
    Buffer html = resource(access, p->url, OPEN, error);
    if (!html.data) { free(p); return NULL; }
    Command start = {p->url[0] == '/' ? OPEN : WEB_DOCUMENT, w, h, html.len};
    bool ok = spawn(p) && transaction(p, start, html.data, access);
    free(html.data);
    if (!ok) {
        label(error, MAX_TITLE, *p->info.status ? p->info.status : "Document renderer stopped");
        close_page(p);
        return NULL;
    }
    const char *hash = strchr(p->url, '#');
    if (hash && !event(p, (Command){FRAGMENT, 0, 0, strlen(hash + 1)}, hash + 1)) {
        label(error, MAX_TITLE, "Cannot reach fragment");
        close_page(p);
        return NULL;
    }
    return p;
}
