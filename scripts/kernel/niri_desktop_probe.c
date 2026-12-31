/* Guest-only user-space probe for niri_desktop.py. No host display or listener. */
#include <X11/Xlib.h>
#include <X11/Xutil.h>
#include <X11/extensions/XTest.h>
#include <X11/extensions/Xdamage.h>
#include <arpa/inet.h>
#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>
#include <zlib.h>
#ifdef NIRI_AUDIO
#include "niri_audio.h"
#endif

/* WIDTH and HEIGHT come from the fixed viewer bounds, never the VM. */
enum { STRIDE = WIDTH * 4 };
/* Fixed-width little-endian records on the x86-64 guest. */
struct event { uint8_t kind, code; uint16_t x, y; };
#ifdef NIRI_WEB
#include "niri_web.h"
#endif
struct strip { uint16_t y, rows; uint32_t size; };
_Static_assert(sizeof(struct event) == 6 && sizeof(struct strip) == 8, "record size");
static volatile sig_atomic_t stopping;

static void stop(int sig) {
    (void)sig;
    stopping = 1;
}

static int64_t millis(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

#ifdef NIRI_AUDIO
static int pcm_open(void) {
    int fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_NONBLOCK, 0);
    if (fd < 0 || bind(fd, (const struct sockaddr *)&pcm_address, sizeof pcm_address)) return -1;
    return fd;
}

/* Only the probe writes stdout. A datagram cannot split a display strip or
 * supply a record header. One extra byte detects truncated datagrams too. */
static int pcm_emit(int fd) {
    unsigned char data[PCM_BLOCK + 1];
    ssize_t n = read(fd, data, sizeof data);
    if (n < 0) return errno == EAGAIN || errno == EINTR;
    if (!n || n > PCM_BLOCK || n % PCM_FRAME) return 1;
    struct strip header = {UINT16_MAX, 0, n};
    return fwrite(&header, sizeof header, 1, stdout) == 1 &&
           fwrite(data, n, 1, stdout) == 1 && !fflush(stdout);
}
#endif

static int inject(Display *d, struct event e) {
    switch (e.kind) {
#ifdef NIRI_WEB
    case 6: case 7: case 8:
        return web_event(e);
#endif
    case 1: case 2: /* key down/up */
        return e.code >= 8 && !e.x && !e.y && XTestFakeKeyEvent(d, e.code, e.kind == 1, 0);
    case 3: case 4: case 5: /* motion, button down/up */
        if (e.x >= WIDTH || e.y >= HEIGHT || (e.kind == 3 ? e.code != 0 : e.code < 1 || e.code > 7))
            return 0;
        return XTestFakeMotionEvent(d, 0, e.x, e.y, 0) &&
               (e.kind == 3 || XTestFakeButtonEvent(d, e.code, e.kind == 4, 0));
    default:
        return 0;
    }
}

/* There is no X11 window manager in this private display. Winit needs a real
 * FocusIn before it will forward keyboard input to the Wayland seat. */
static int focus(Display *d, Window root) {
    Window parent, top, *children;
    unsigned count;
    if (!XQueryTree(d, root, &top, &parent, &children, &count)) return 0;
    Window target = None;
    for (unsigned i = 0; i < count; ++i) {
        XWindowAttributes a;
        if (XGetWindowAttributes(d, children[i], &a) && a.map_state == IsViewable &&
            a.width == WIDTH && a.height == HEIGHT && a.class == InputOutput)
            target = children[i];
    }
    XFree(children);
    return target && XSetInputFocus(d, target, RevertToParent, CurrentTime);
}

/* Only send changed rows. XDamage coalesces redraws, including those made
 * while we read back the previous image. The first strip is the whole screen. */
static int capture(Display *d, Window root, int first) {
    static unsigned char previous[HEIGHT * STRIDE], packed[HEIGHT * STRIDE + 8192];
    XImage *im = XGetImage(d, root, 0, 0, WIDTH, HEIGHT, AllPlanes, ZPixmap);
    if (!im || im->byte_order != LSBFirst || im->bits_per_pixel != 32 || im->bytes_per_line != STRIDE ||
        im->red_mask != 0xff0000 || im->green_mask != 0xff00 || im->blue_mask != 0xff) return 0;
    unsigned top = 0, end = HEIGHT;
    if (!first) {
        while (top < end && !memcmp(previous + top*STRIDE, im->data + top*STRIDE, STRIDE)) ++top;
        while (top < end && !memcmp(previous + (end-1)*STRIDE, im->data + (end-1)*STRIDE, STRIDE)) --end;
    }
    int ok = 1;
    if (end > top) {
        unsigned n = (end-top) * STRIDE;
        unsigned char *data = previous + top*STRIDE;
        memcpy(data, im->data + top*STRIDE, n);
        uLongf len = sizeof packed;
        if (compress2(packed, &len, data, n, Z_BEST_SPEED) != Z_OK) return 0;
        struct strip header = {top, end-top, len};
        ok = fwrite(&header, sizeof header, 1, stdout) == 1 &&
             fwrite(packed, len, 1, stdout) == 1 && !fflush(stdout);
    }
    XDestroyImage(im);
    return ok;
}

int main(void) {
    /* Form's private --input-bytes endpoint is a pipe, not a host TCP grant. */
    struct sockaddr_in addr = {.sin_family = AF_INET, .sin_port = htons(1),
                               .sin_addr.s_addr = htonl(0x7f000002)};
    int input = socket(AF_INET, SOCK_STREAM, 0);
    if (input < 0 || connect(input, (struct sockaddr *)&addr, sizeof addr)) return 60;
    Display *d = XOpenDisplay(NULL);
    int damage_base, event, error, major, minor;
    if (!d || DisplayWidth(d, 0) != WIDTH || DisplayHeight(d, 0) != HEIGHT ||
        !XTestQueryExtension(d, &event, &error, &major, &minor) ||
        !XDamageQueryExtension(d, &damage_base, &error)) return 61;
    Window root = DefaultRootWindow(d);
    if (!focus(d, root)) return 66;
    Damage damage = XDamageCreate(d, root, XDamageReportNonEmpty);
    struct pollfd fds[] = {
        {input, POLLIN, 0}, {ConnectionNumber(d), POLLIN, 0},
#ifdef NIRI_AUDIO
        {pcm_open(), POLLIN, 0},
#endif
    };
#ifdef NIRI_AUDIO
    if (fds[2].fd < 0) return 67;
    int64_t pcm_due = 0;
#endif
    struct event batch[256];
    size_t partial = 0;
    int dirty = 1, first = 1;
    int64_t next = 0;
    /* Finish any in-flight strip before the terminal's exit closes the stream. */
    signal(SIGTERM, stop);
    while (!stopping) {
        while (XPending(d)) {
            XEvent e;
            XNextEvent(d, &e);
            if (e.type == damage_base + XDamageNotify) dirty = 1;
        }
        int64_t now = millis();
        if (dirty && now >= next) {
            XDamageSubtract(d, damage, None, None);
            if (!capture(d, root, first)) return 62;
            first = dirty = 0;
            next = now + 33;
            continue;
        }
        int timeout = dirty ? (int)(next - now) : 250;
#ifdef NIRI_AUDIO
        /* Charge a full 20 ms even for a short or malformed packet. Let
         * the bounded guest queue throttle play, never input or redraw. */
        fds[2].events = now >= pcm_due ? POLLIN : 0;
        if (now < pcm_due && pcm_due - now < timeout) timeout = pcm_due - now;
#endif
        if (poll(fds, sizeof fds / sizeof *fds, timeout) < 0) {
            if (errno == EINTR) continue;
            return 63;
        }
        if (fds[0].revents) {
            ssize_t n = read(input, (char *)batch + partial, sizeof batch - partial);
            if (n < 0) return 64;
            if (!n) return partial ? 65 : 0;
            size_t bytes = partial + n, count = bytes / sizeof *batch;
            for (size_t i = 0; i < count; ++i)
                if (!inject(d, batch[i])) return 65;
            partial = bytes % sizeof *batch;
            memmove(batch, batch + count, partial);
            XFlush(d);
        }
#ifdef NIRI_AUDIO
        if (fds[2].revents) {
            if (!(fds[2].revents & POLLIN) || !pcm_emit(fds[2].fd)) return 68;
            now = millis();
            if (pcm_due < now - 4 * PCM_MS) pcm_due = now;
            pcm_due += PCM_MS;
        }
#endif
    }
    return 0;
}
