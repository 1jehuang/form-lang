/* Compile the actual guest main with memory-only endpoints. No X11 library,
 * device, terminal or socket is needed or used. One scenario per process. */
#ifdef NDEBUG
#error "niri-fb vectors require assertions"
#endif
#define _GNU_SOURCE
#include <X11/Xlib.h>
#include <assert.h>
#include <sys/ioctl.h>
#include <time.h>
#undef DisplayWidth
#undef DisplayHeight
#undef DefaultDepth
#undef DefaultRootWindow
#undef ConnectionNumber
#define DisplayWidth(d, i) 1280
#define DisplayHeight(d, i) 800
#define DefaultDepth(d, i) 24
#define DefaultRootWindow(d) 100
#define ConnectionNumber(d) 101

static int step;
static int fixture_ioctl(int, unsigned long, void *);
#define clock_gettime(id, out)                                                 \
  (*(out) = (struct timespec){.tv_sec = step + 1}, 0)
#define ioctl fixture_ioctl
#define open fixture_open
#define pread fixture_pread
#define pwrite fixture_pwrite
#define tcgetattr fixture_get
#define tcsetattr fixture_set
#define read fixture_read
#define poll fixture_poll
#define _exit fixture_exit
#define main bridge_main
#include "niri_fb.c"
#undef main

static int w, h, line, reversed, view_w, view_h;
static const char *fault;
static int fail(const char *name) { return !strcmp(name, fault); }
static uint32_t *panel;
static int terminal_calls, wrote, writes, reads;

int fixture_open(const char *path, int flags, ...) {
  assert(!fail("auth") && !fail("remote"));
  assert(flags & O_CLOEXEC);
  if (!strcmp(path, "/dev/fb0"))
    return 10;
  if (!strcmp(path, "/dev/input/event0")) {
    assert(flags & O_NONBLOCK);
    return 11;
  }
  assert(!strcmp(path, "/dev/tty1"));
  return 12;
}

static int fixture_ioctl(int fd, unsigned long req, void *arg) {
  if (fd == 10 && req == FBIOGET_FSCREENINFO) {
    struct fb_fix_screeninfo *f = arg;
    *f = (struct fb_fix_screeninfo){.id = "FormFB",
                                    .visual = FB_VISUAL_TRUECOLOR,
                                    .line_length = line,
                                    .smem_len = line * h - fail("extent")};
    if (fail("id"))
      f->id[6] = 'x';
  } else if (fd == 10 && req == FBIOGET_VSCREENINFO) {
    struct fb_var_screeninfo *v = arg;
    *v = (struct fb_var_screeninfo){.xres = w,
                                    .yres = h,
                                    .xres_virtual = w,
                                    .yres_virtual = h,
                                    .bits_per_pixel = 32,
                                    .yoffset = fail("offset"),
                                    .red = {reversed ? 0u : 16u, 8, 0},
                                    .green = {8, 8, 0},
                                    .blue = {reversed ? 16u : 0u, 8, 0}};
    if (fail("order"))
      v->blue.offset = v->red.offset;
  } else if (fd == 11 && req == EVIOCGVERSION) {
    *(int *)arg = EV_VERSION;
  } else {
    assert(fd == 11 && req == EVIOCGBIT(EV_KEY, 16));
    const uint64_t caps[] = {0xfffffffffffffffe, 0xe000ffdf01cfffff};
    memcpy(arg, caps, sizeof caps);
    if (fail("no-f12"))
      ((uint32_t *)arg)[2] &= ~(1u << 24);
    return 16;
  }
  return 0;
}

static uint32_t initial(int x, int y) {
  if (x >= w)
    return 0xdeadbeef;
  /* Constant rows, arbitrary nonzero suffixes and incompressible rows. */
  int patterned = y % 3 == 1 || (y % 3 == 2 && x < 600);
  return 0xe0000000u | (y << 12) | (patterned ? x : 0);
}

int fixture_get(int fd, struct termios *t) {
  assert(fd == 0 || fd == 12);
  *t = (struct termios){.c_lflag = fd ? ECHO : ECHO | ICANON | ISIG};
  return 0;
}
int fixture_set(int fd, int action, const struct termios *t) {
  assert(action == TCSAFLUSH);
  if (!terminal_calls++) {
    assert(!fd && !(t->c_lflag & (ECHO | ICANON | ISIG)));
    assert(line >= w * 4 && !(line % 4));
    panel = malloc((size_t)line * h);
    assert(panel);
    for (int y = 0; y < h; y++)
      for (int x = 0; x < line / 4; x++)
        panel[y * (line / 4) + x] = initial(x, y);
  } else {
    assert(fd == (terminal_calls == 2 ? 12 : 0));
    assert(t->c_lflag == (fd ? ECHO : ECHO | ICANON | ISIG));
    if (fd && fail("terminal"))
      return -1;
  }
  return 0;
}

static size_t chunk(int fd, off_t off, size_t n) {
  assert(fd == 10 && off >= 0 && off < line * h);
  assert(n && off % line + n <= (size_t)w * 4); /* even reads skip padding */
  return n > 2047 ? 2047 : n; /* short transfer splitting a pixel */
}
ssize_t fixture_pread(int fd, void *dst, size_t n, off_t off) {
  n = chunk(fd, off, n);
  if (!reads++) {
    errno = EINTR;
    return -1;
  }
  if (fail("read") && off >= line)
    return 0;
  memcpy(dst, (char *)panel + off, n);
  return n;
}
ssize_t fixture_pwrite(int fd, const void *src, size_t n, off_t off) {
  n = chunk(fd, off, n);
  assert(!fail("read"));
  if (!writes++) {
    errno = EINTR;
    return -1;
  }
  if ((fail("write") && writes == 3) || (fail("restore") && !active && !off)) {
    errno = EIO;
    return -1;
  }
  memcpy((char *)panel + off, src, n);
  wrote += n;
  return n;
}

/* Disjoint changes at both edges and the center. The third frame differs
 * only in X padding and the high byte, so must not cause a panel write. */
static int changed(int x, int y) {
  return (x < 3 && y < 3) || (x >= 1277 && y >= 797) ||
         (x >= 638 && x < 642 && y >= 398 && y < 402);
}
static uint32_t color(int x, int y) {
  return (0x1256ab + 1280 * y + x) ^ (step && changed(x, y) ? 0xffffff : 0);
}
static void check_frame(void) {
  int dx = (w - view_w) / 2, dy = (h - view_h) / 2;
  int expected = step ? 0 : w * h * 4;
  for (int y = 0; y < h; y++) {
    for (int x = 0; x < line / 4; x++) {
      uint32_t want = x < w ? 0 : 0xdeadbeef;
      if (x >= dx && x < dx + view_w && y >= dy && y < dy + view_h) {
        int sx = (x - dx) * 1280 / view_w, sy = (y - dy) * 800 / view_h;
        want = color(sx, sy);
        if (reversed)
          want = (want >> 16) | (want & 0xff00) | ((want & 255) << 16);
        if (step == 1 && changed(sx, sy))
          expected += 4;
      }
      assert(panel[y * (line / 4) + x] == want);
    }
  }
  assert(wrote == expected);
  wrote = 0;
}
static void check_restore(void) {
  assert(terminal_calls == 3);
  for (int y = 0; y < h; y++)
    for (int x = 0; x < line / 4; x++)
      if (!fail("restore") || y || x >= w)
        assert(panel[y * (line / 4) + x] == initial(x, y));
}

/* The only symbols satisfying Xlib calls in this executable. */
XErrorHandler XSetErrorHandler(XErrorHandler fn) { return NULL; }
static XIOErrorHandler on_disconnect;
XIOErrorHandler XSetIOErrorHandler(XIOErrorHandler fn) {
  on_disconnect = fn;
  return NULL;
}
Display *XOpenDisplay(const char *name) {
  assert(!strcmp(name, "unix/:88"));
  return (Display *)&panel;
}
Bool XDamageQueryExtension(Display *d, int *base, int *err) {
  *base = 96;
  return True;
}
Bool XTestQueryExtension(Display *d, int *event, int *err, int *major,
                         int *minor) {
  return !fail("xtest");
}
Status XQueryTree(Display *d, Window w, Window *r, Window *p, Window **c,
                  unsigned *n) {
  static Window children[] = {11, 12};
  *c = children;
  *n = 2;
  return True;
}
Status XGetWindowAttributes(Display *d, Window w, XWindowAttributes *a) {
  *a = (XWindowAttributes){.map_state = IsViewable,
                           .class = InputOutput,
                           .width = w == 12 || fail("ambiguous") ? 1280 : 1,
                           .height = 800};
  return True;
}
int XFree(void *p) { return 1; }
static Window focused;
int XSetInputFocus(Display *d, Window w, int r, Time t) {
  focused = w;
  return 1;
}
int XSelectInput(Display *d, Window w, long mask) {
  assert(focused == 12);
  return 1;
}
int XGetInputFocus(Display *d, Window *w, int *r) {
  *w = focused;
  return 1;
}
Damage XDamageCreate(Display *d, Drawable w, int level) {
  assert(w == 100 && level == XDamageReportNonEmpty);
  return 45;
}
static int pending, captures;
int XPending(Display *d) { return pending; }
int XNextEvent(Display *d, XEvent *e) {
  assert(pending-- > 0);
  e->type = fail("lost") ? FocusOut : 96 + XDamageNotify;
  return 1;
}
void XDamageSubtract(Display *d, Damage damage, XserverRegion repair,
                     XserverRegion parts) {
  assert(damage == 45 && !repair && !parts && captures++ == step);
}
static int destroy_image(XImage *im) {
  free(im->data);
  free(im);
  return 1;
}
XImage *XGetImage(Display *d, Drawable w, int x, int y, unsigned width,
                  unsigned height, unsigned long mask, int format) {
  assert(captures == step + 1 && w == 100 && !x && !y && width == 1280 &&
         height == 800);
  int stride = 1280 + 7 + step;
  XImage *im = calloc(1, sizeof *im);
  assert(im);
  *im = (XImage){.width = width,
                 .height = height,
                 .format = format,
                 .depth = 24,
                 .bits_per_pixel = 32,
                 .byte_order = LSBFirst,
                 .red_mask = 0xff0000,
                 .green_mask = 0xff00,
                 .blue_mask = 0xff,
                 .bytes_per_line = stride * 4,
                 .f.destroy_image = destroy_image};
  im->data = malloc(stride * height * 4);
  assert(im->data);
  for (int j = 0; j < 800; j++)
    for (int i = 0; i < stride; i++)
      ((uint32_t *)im->data)[j * stride + i] =
          (0xf0u + step) << 24 | color(i, j);
  if (fail("stride"))
    im->bytes_per_line = 5116;
  if (fail("mask"))
    im->blue_mask = 0xff00;
  if (fail("depth"))
    im->depth = 32;
  if (fail("endian"))
    im->byte_order = MSBFirst;
  return im;
}

static int sent, drained;
static const int expected_keys[] = {50, 38,  -38, -50, 47,  -47,
                                    36, -36, 37,  108, -37, -108};
int XTestFakeKeyEvent(Display *d, unsigned k, Bool down, unsigned long delay) {
  if (fail("inject") && down && k == 54)
    return False;
  assert(!delay && sent < (int)(sizeof expected_keys / sizeof *expected_keys));
  assert(expected_keys[sent++] == (down ? (int)k : -(int)k));
  return !(fail("release") && k == 37 && !down);
}
int XFlush(Display *d) { return 1; }
int XSync(Display *d, Bool discard) { return 1; }
int XCloseDisplay(Display *d) { return 1; }

int fixture_poll(struct pollfd *fds, nfds_t n, int timeout) {
  assert(n == 3 && fds[0].fd == 11 && !fds[1].fd && fds[2].fd == 101);
  assert(step < 3 && timeout > 0 && timeout <= 33);
  check_frame();
  step++;
  pending = step < 3 ? 2 : 0; /* coalesce two damage events per capture */
  if (step == 2 && fail("disconnect")) {
    assert(on_disconnect);
    on_disconnect(display);
  }
  if (step == 2 && fail("interrupt")) {
    stop(SIGTERM);
    errno = EINTR;
    return -1;
  }
  fds[0].revents = step == 2 ? 0 : POLLIN;
  fds[1].revents = step == 1 ? POLLIN : 0;
  fds[2].revents = fail("hangup") && step == 2 ? POLLHUP : pending ? POLLIN : 0;
  return step == 1 ? 3 : 1;
}
ssize_t fixture_read(int fd, void *dst, size_t size) {
  if (!fd) {
    assert(size >= 6);
    memcpy(dst, "relay\n", 6);
    drained++;
    return 6;
  }
  assert(fd == 11);
#define KEY(k, v)                                                              \
  {                                                                            \
    .type = EV_KEY, .code = KEY_##k, .value = v                                \
  }
  const struct input_event batch[] = {{.type = EV_MSC, .code = MSC_SCAN},
                                      KEY(LEFTSHIFT, 1),
                                      KEY(A, 1),
                                      KEY(A, 2),
                                      KEY(A, 1),
                                      KEY(A, 0),
                                      KEY(A, 0),
                                      KEY(LEFTSHIFT, 0),
                                      KEY(SEMICOLON, 1),
                                      KEY(SEMICOLON, 0),
                                      KEY(ENTER, 1),
                                      KEY(ENTER, 0),
                                      KEY(LEFTCTRL, 1),
                                      KEY(RIGHTALT, 1),
                                      KEY(F12, 2),
                                      KEY(F12, 0),
                                      {.type = EV_SYN, .code = SYN_REPORT}};
  if (step == 1) {
    assert(size >= sizeof batch);
    memcpy(dst, batch, sizeof batch);
    return sizeof batch;
  }
  assert(step == 3);
  struct input_event quit[] = {KEY(F12, 1), KEY(B, 1)};
  if (fail("dropped"))
    quit[0] = (struct input_event){.type = EV_SYN, .code = SYN_DROPPED};
  if (fail("eof"))
    return 0;
  if (fail("inject"))
    quit[0].code = KEY_C;
  if (fail("code"))
    quit[0].code = 248;
  if (fail("value"))
    quit[0].value = -1;
  memcpy(dst, quit, sizeof quit);
  return sizeof quit - fail("short");
}
void fixture_exit(int status) {
  assert(fail("disconnect") && status == 1);
  check_restore();
  exit(status);
}
int main(int argc, char **argv) {
  assert(argc == 8);
  w = atoi(argv[1]);
  h = atoi(argv[2]);
  line = atoi(argv[3]);
  reversed = atoi(argv[4]);
  view_w = atoi(argv[5]);
  view_h = atoi(argv[6]);
  fault = argv[7];
  assert(!setenv("DISPLAY", fail("remote") ? "host:88" : ":88", 1));
  assert(!setenv("XAUTHORITY", fail("auth") ? "" : "/fixture", 1));
  int rc = bridge_main(1, argv);
  if (terminal_calls)
    check_restore();
  if (step) {
    assert(drained == 1);
    assert(sent == (int)(sizeof expected_keys / sizeof *expected_keys));
  }
  if (!rc)
    assert(step == 3 && terminal_calls == 3);
  free(panel);
  return rc;
}
