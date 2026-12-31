#include "session.h"
#include "agent.h"
#include <curl/curl.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

const char *executable;

static const char help[] =
    "Usage: form-browser [--online] [--size WxH] [FILE.html | https://host/path]\n"
    "       [--action EVENT ...] [--dump] [--snapshot FILE.png]\n"
    "       form-browser --agent [--online] [--size WxH] [FILE.html | https://host/path]\n"
    "       form-browser --form-plan FILE.html|https://host/path  (field hints only)\n"
    "       form-browser --mobile   (one private stdio session, bundled Start + public HTTPS)\n\n"
    "No arguments opens the bundled start page. Local links stay under the\n"
    "initial directory. --online permits public HTTPS without credentials.\n"
    "An explicit HTTPS start URL also enables online reading. Scripts run\n"
    "only for local pages. Use trusted fixtures, not personal data.\n\n"
    "--agent (or --headless): one live tab, JSON observations over stdio.\n"
    "  observe [OFFSET|viewport], click REF, focus REF, fill REF TEXT,\n"
    "  form-plan, selection, screenshot, quit. Use refs from the latest revision.\n"
    "  One event per line. Only screenshot returns PNG bytes after its JSON line.\n"
    "Headless events: tab, shift-tab, enter, back, forward, reload, erase,\n"
    "  open:URL, click:X,Y, hover:X,Y, resize:WxH, scroll:Y, pan-left:X,Y, pan-right:X,Y, type:TEXT,\n"
    "  replace:TEXT, find:TEXT, find-next, find-prev, select:X,Y, extend:X,Y, select-all,\n"
    "  clear-selection. Coordinates are in page viewport pixels.\n";

/* The platform supplies only disjoint storage and the output stream. */
Buffer encode_frame(const uint32_t *pixels, unsigned width, unsigned height) {
    size_t cap = brPngBound(width, height);
    Buffer result = {0};
    if (!cap || !pixels) return result;
    unsigned char *out = malloc(cap), *work = malloc(36864);
    if (out && work) result.len = brPng(W(pixels), width, height, W(out), cap, W(work));
    free(work);
    if (result.len && result.len <= cap) result.data = out;
    else { free(out); result.len = 0; }
    return result;
}

bool snapshot(Page *p, const char *output) {
    Buffer image = encode_frame(p->pixels, p->w, p->h);
    if (!image.data) { fputs("snapshot: encoding failed\n", stderr); return false; }
    FILE *file = fopen(output, "wb");
    bool ok = file && fwrite(image.data, 1, image.len, file) == image.len;
    if (file && fclose(file)) ok = false;
    if (!ok) perror("snapshot");
    free(image.data);
    return ok;
}

static bool number(const char *s, unsigned *n, char sep, const char **rest) {
    if (*s < '0' || *s > '9') return false;
    char *tail;
    unsigned long x = strtoul(s, &tail, 10);
    if (*tail != sep || x > UINT_MAX) return false;
    if (rest) *rest = tail + 1;
    *n = x;
    return true;
}

bool pair(const char *s, unsigned *a, unsigned *b, char sep) {
    return number(s, a, sep, &s) && number(s, b, 0, NULL) &&
           (sep != 'x' || (*a >= MIN_WIDTH && *b >= MIN_HEIGHT &&
                           *a <= MAX_WIDTH && *b <= MAX_HEIGHT));
}

bool visit(Driver *d, unsigned action, const char *ref) {
    char url[URL_CAP];
    d->http_failure = 0;
    if (!location(&d->tab, action, ref, url)) {
        label(d->error, sizeof d->error, "Invalid URL or history boundary");
        if (!d->mobile && !d->agent) fprintf(stderr, "%s\n", d->error);
        return false;
    }
    if (same_document(&d->tab, action, url)) return fragment(&d->tab, action, url);
    Access access = {.root = d->root, .online = d->online, .bundled = d->bundled,
                     .deferred = d->agent};
    Page *next = load_page(&access, url, d->w, d->h, d->error);
    if (!next) {
        d->http_failure = access.http_failure;
        if (!d->mobile && !d->agent) fprintf(stderr, "%s\n", d->error);
        return false;
    }
    if (commit(&d->tab, action, next)) return true;
    close_page(next);
    return false;
}

bool dispatch(Driver *d, Command cmd, const void *data) {
    Page *p = d->tab.page;
    if (!event(p, cmd, data)) { d->stopped = true; return false; }
    if (p->refused) return false;
    /* Even a failed follow-up visit may have changed the old document. */
    d->acted = true;
    return !*p->info.target || visit(d, VISIT, p->info.target);
}

bool step(Driver *d, const char *text) {
    Command c = {0};
    const char *arg = strchr(text, ':');
    if (arg) ++arg;
    if (!strcmp(text, "back")) return visit(d, BACK, NULL);
    if (!strcmp(text, "forward")) return visit(d, FORWARD, NULL);
    if (!strcmp(text, "reload")) return visit(d, RELOAD, NULL);
    if (!strncmp(text, "open:", 5)) return visit(d, VISIT, arg);
    if (!strcmp(text, "tab")) c.op = TAB;
    else if (!strcmp(text, "shift-tab")) { c.op = TAB; c.a = 1; }
    else if (!strcmp(text, "enter")) c.op = ACTIVATE;
    else if (!strcmp(text, "erase")) c.op = ERASE;
    else if (!strcmp(text, "select-all")) c.op = ALL_TEXT;
    else if (!strcmp(text, "find-next")) c = (Command){FIND, 1, 1, 0};
    else if (!strcmp(text, "find-prev")) c = (Command){FIND, 2, 1, 0};
    else if (!strcmp(text, "clear-selection")) c.op = CLEAR_TEXT;
    else if (!strncmp(text, "select:", 7) || !strncmp(text, "extend:", 7)) {
        c.op = *text == 's' ? PICK_TEXT : EXTEND_TEXT;
        if (!pair(arg, &c.a, &c.b, ',')) return false;
    } else if (!strncmp(text, "click:", 6) || !strncmp(text, "hover:", 6)) {
        c.op = *text == 'c' ? CLICK : HOVER;
        if (!pair(arg, &c.a, &c.b, ',')) return false;
    } else if (!strncmp(text, "pan-left:", 9) || !strncmp(text, "pan-right:", 10)) {
        c.op = text[4] == 'l' ? PAN_LEFT : PAN_RIGHT;
        if (!pair(arg, &c.a, &c.b, ',')) return false;
    } else if (!strncmp(text, "resize:", 7)) {
        if (!pair(arg, &c.a, &c.b, 'x')) return false;
        c.op = RESIZE;
        d->w = c.a;
        d->h = c.b;
    } else if (!strncmp(text, "scroll:", 7)) {
        c.op = SCROLL;
        if (!number(arg, &c.a, 0, NULL)) return false;
    } else if (!strncmp(text, "type:", 5) || !strncmp(text, "replace:", 8) ||
               !strncmp(text, "find:", 5)) {
        c.op = *text == 't' ? INSERT : *text == 'r' ? REPLACE : FIND;
        if (strlen(arg) >= URL_CAP || (c.op == FIND && strlen(arg) > 128)) return false;
        c.len = strlen(arg);
    } else return false;
    return dispatch(d, c, arg);
}

static int local_root(const char *file, char *home) {
    char path[PATH_MAX];
    if (!realpath(file, path)) return -1;
    char *name = strrchr(path, '/');
    if (!name || strlen(name) >= URL_CAP || strpbrk(name, "?#")) { errno = EINVAL; return -1; }
    strcpy(home, name);
    *name = 0;
    return open(*path ? path : "/", O_DIRECTORY | O_RDONLY | O_CLOEXEC);
}

int run_browser(int argc, char **argv) {
    Driver d = {.root = -1, .w = 1024, .h = 680};
    const char *start = NULL, *output = NULL, *actions[256];
    unsigned count = 0;
    bool dump = false, plan = false;
    char bundle[PATH_MAX], home[URL_CAP];
    d.mobile = argc == 2 && !strcmp(argv[1], "--mobile");
    for (int i = 1; !d.mobile && i < argc; ++i) {
        const char *arg = argv[i];
        if (!strcmp(arg, "--help")) { fputs(help, stdout); return 0; }
        if (!strcmp(arg, "--online")) d.online = true;
        else if (!strcmp(arg, "--form-plan")) plan = true;
        else if (!strcmp(arg, "--agent") || !strcmp(arg, "--headless")) d.agent = true;
        else if (!strcmp(arg, "--dump")) dump = true;
        else if (!strcmp(arg, "--snapshot") && i + 1 < argc) output = argv[++i];
        else if (!strcmp(arg, "--size") && i + 1 < argc) {
            if (!pair(argv[++i], &d.w, &d.h, 'x')) goto usage;
        } else if (!strcmp(arg, "--action") && i + 1 < argc && count < 256)
            actions[count++] = argv[++i];
        else if (*arg == '-' || start) goto usage;
        else start = arg;
    }
    if (plan) {
        if (argc != 3 || !start) goto usage;
        d.agent = true; /* defer painting and suppress page-controlled diagnostics */
    }
    if (d.agent && (dump || count || output)) goto usage;
    d.bundled = d.mobile || (d.agent && !start);
    if (!start) {
        const char *slash = strrchr(executable, '/');
        if (!slash || snprintf(bundle, sizeof bundle, "%.*s/pages/index.html",
            (int)(slash - executable), executable) >= (int)sizeof bundle) goto usage;
        start = access(bundle, R_OK) == 0 ? bundle : "/usr/share/form-browser/index.html";
    }
    if (d.bundled) {
        /* Never realpath an index symlink into a different root. */
        if (start != bundle) strcpy(bundle, start);
        *strrchr(bundle, '/') = 0;
        d.root = open(bundle, O_DIRECTORY | O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
        if (d.root < 0) return 1;
        strcpy(home, "/index.html");
        if (d.mobile) d.online = true;
    } else if (!strncasecmp(start, "https://", 8)) {
        if (!brResolve(W("/"), W(start), W(home))) goto usage;
        d.online = true;
    } else {
        d.root = local_root(start, home);
        if (d.root < 0) { perror("Cannot open page directory"); return 1; }
    }
    int rc = 0;
    if (plan) {
        /* No ordinary observation, even on error. Never plan for a redirect. */
        if (!visit(&d, VISIT, home) || strcmp(d.tab.page->url, home) ||
            !print_form_plan(d.tab.page, 1)) rc = 1;
        close_page(d.tab.page);
    } else if (d.mobile || d.agent) {
        rc = d.mobile ? mobile_session(&d, home) : agent_session(&d, home);
        close_page(d.tab.page);
    } else if (dump || count || output) {
        bool ok = visit(&d, VISIT, home);
        for (unsigned i = 0; ok && i < count; ++i) {
            ok = step(&d, actions[i]);
            if (!ok) fprintf(stderr, "Browser action %u failed\n", i + 1);
        }
        if (ok && output) ok = snapshot(d.tab.page, output);
        if (ok && (dump || !output)) ok = event(d.tab.page, (Command){.op=DUMP}, NULL);
        close_page(d.tab.page);
        if (!ok) rc = 1;
    } else rc = gui(home, d.root, d.online, d.w, d.h);
    if (d.root >= 0) close(d.root);
    return rc;
usage:
    fputs(help, stderr);
    return 2;
}

int main(int argc, char **argv) {
    signal(SIGPIPE, SIG_IGN);
    if (argc == 2 && !strcmp(argv[1], "--renderer")) _exit(renderer());
    /* Preserve the protocol's stdin/stdout fd reservation even when the
     * app was started by a compositor with closed standard descriptors. */
    for (int i = 0; i < 3; ++i)
        if (fcntl(i, F_GETFD) == -1 && open("/dev/null", O_RDWR) != i) return 1;
    char path[PATH_MAX];
    if (!realpath("/proc/self/exe", path) && !realpath(argv[0], path)) return 1;
    executable = path;
    if (curl_global_init(CURL_GLOBAL_DEFAULT)) return 1;
    int rc = run_browser(argc, argv);
    curl_global_cleanup();
    return rc;
}
