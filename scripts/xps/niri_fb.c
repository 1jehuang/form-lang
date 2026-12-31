/* Untrusted Arch guest process. One private Xvfb, a single focused winit
 * desktop, and exclusive use of the guest's fixed FormFB mode. No modeset,
 * host display, pointer, clipboard or network transport. */
#define _GNU_SOURCE
#include <X11/Xlib.h>
#include <X11/Xutil.h>
#include <X11/extensions/XTest.h>
#include <X11/extensions/Xdamage.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/fb.h>
#include <linux/input.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

enum { SW = 1280, SH = 800, MAX_W = 4096, MAX_H = 2160 };
static int fb, keys, vt, width, height, pitch, swap_rb;
static int left, top, vw, vh, source_x[MAX_W];
static struct termios console, slave;
static int active, saved;
static uint32_t row[MAX_W];
static struct saved_row {
  uint32_t *prefix, fill;
  int count;
} original[MAX_H];

/* TtyNodes.form: fbAdmit, fbInfo and fbIO. Reject unknown layouts before
 * computing a byte offset. Neither reads nor writes include pitch padding. */
static int geometry(struct fb_fix_screeninfo f, struct fb_var_screeninfo v) {
  if (memcmp(f.id, "FormFB", 7) || f.type != FB_TYPE_PACKED_PIXELS ||
      f.visual != FB_VISUAL_TRUECOLOR || v.xres < 640 || v.xres > MAX_W ||
      v.yres < 480 || v.yres > MAX_H || v.xres_virtual != v.xres ||
      v.yres_virtual != v.yres || v.xoffset || v.yoffset || v.rotate ||
      v.bits_per_pixel != 32 || v.grayscale || v.nonstd || v.transp.length ||
      v.red.msb_right || v.green.msb_right || v.blue.msb_right ||
      v.red.length != 8 || v.green.length != 8 || v.blue.length != 8 ||
      v.green.offset != 8 ||
      !((v.red.offset == 16 && !v.blue.offset) ||
        (v.blue.offset == 16 && !v.red.offset)) ||
      f.line_length < v.xres * 4 || f.line_length > MAX_W * 4 ||
      f.line_length % 4 || f.smem_len != f.line_length * v.yres)
    return 0;
  width = v.xres;
  height = v.yres;
  pitch = f.line_length;
  swap_rb = !v.red.offset;
  /* Center a nearest-neighbor aspect fit, including on 4:3 firmware modes. */
  vw = width * SH > height * SW ? height * SW / SH : width;
  vh = width * SH < height * SW ? width * SH / SW : height;
  left = (width - vw) / 2;
  top = (height - vh) / 2;
  for (int x = 0; x < vw; x++)
    source_x[x] = x * SW / vw;
  return 1;
}

static int transfer(int writing, int y, int start, int end) {
  uint8_t *data = (uint8_t *)(row + start);
  size_t bytes = (end - start) * 4;
  off_t offset = y * pitch + start * 4;
  while (bytes) {
    ssize_t n = writing ? pwrite(fb, data, bytes, offset)
                        : pread(fb, data, bytes, offset);
    if (n < 0 && errno == EINTR)
      continue;
    if (n <= 0)
      return 0;
    bytes -= n;
    offset += n;
    data += n;
  }
  return 1;
}

/* Like fb_foot, store a repeated suffix once, including all reserved bits.
 * No pixel is published until the entire visible surface has been saved. */
static int snapshot(void) {
  for (int y = 0; y < height; y++) {
    if (!transfer(0, y, 0, width))
      return 0;
    struct saved_row *s = &original[y];
    s->fill = row[width - 1];
    int n = width - 1;
    while (n && row[n - 1] == s->fill)
      n--;
    if (n) {
      s->prefix = malloc(n * 4);
      if (!s->prefix)
        return 0;
      memcpy(s->prefix, row, n * 4);
    }
    s->count = n;
  }
  saved = 1;
  return 1;
}

static int restore(void) {
  if (!active)
    return 1;
  active = 0;
  int ok = 1;
  if (saved) {
    for (int y = 0; y < height; y++) {
      const struct saved_row *s = &original[y];
      if (s->count)
        memcpy(row, s->prefix, s->count * 4);
      for (int x = s->count; x < width; x++)
        row[x] = s->fill;
      if (!transfer(1, y, 0, width))
        ok = 0;
    }
  }
  /* Flush both cursors: script(1) can relay the VT's copy to the PTY. */
  if (tcsetattr(vt, TCSAFLUSH, &console))
    ok = 0;
  if (tcsetattr(0, TCSAFLUSH, &slave))
    ok = 0;
  return ok;
}

static uint32_t rgb(const char *line, int x) {
  uint32_t pixel;
  memcpy(&pixel, line + x * 4, 4);
  return pixel & 0xffffff;
}

/* XDamage reports that *something* changed, often the entire winit window.
 * Compare the actual sampled pixels. Only write a changed span per row after
 * the first frame, so the blinking cursor does not repaint the panel. */
static int blit(const XImage *im, const XImage *prev) {
  if (!im || !im->data || im->width != SW || im->height != SH || im->xoffset ||
      im->format != ZPixmap || im->depth != 24 || im->bits_per_pixel != 32 ||
      im->byte_order != LSBFirst || im->bytes_per_line < SW * 4 ||
      im->bytes_per_line > MAX_W * 4 || im->bytes_per_line % 4 ||
      im->red_mask != 0xff0000 || im->green_mask != 0xff00 ||
      im->blue_mask != 0xff)
    return 0;
  for (int y = 0; y < height; y++) {
    int start = width, end = 0;
    if (!prev) {
      memset(row, 0, width * 4);
      start = 0;
      end = width;
    }
    if (y >= top && y < top + vh) {
      int sy = (y - top) * SH / vh;
      const char *src = im->data + sy * im->bytes_per_line;
      const char *old = prev ? prev->data + sy * prev->bytes_per_line : NULL;
      if (old && !memcmp(src, old, SW * 4))
        continue;
      for (int x = 0; x < vw; x++) {
        uint32_t pixel = rgb(src, source_x[x]);
        if (old && pixel != rgb(old, source_x[x])) {
          if (!end)
            start = left + x;
          end = left + x + 1;
        }
        row[left + x] = swap_rb ? __builtin_bswap32(pixel) >> 8 : pixel;
      }
    }
    if (end && !transfer(1, y, start, end))
      return 0;
  }
  return 1;
}

static volatile sig_atomic_t stopped;
static Display *display;
static int x_error;
static unsigned char held[256];

static void stop(int sig) { stopped = sig; }
static int protocol_error(Display *d, XErrorEvent *e) {
  (void)d;
  (void)e;
  x_error = 1;
  return 0;
}

/* Xlib's default I/O error path terminates the process without returning to
 * the loop. Never re-enter Xlib on a broken connection. */
static int disconnected(Display *d) {
  (void)d;
  if (!restore())
    fputs("niri-fb: restore failed\n", stderr);
  fputs("niri-fb: Xvfb disconnected\n", stderr);
  _exit(1);
}

/* EV_KEY uses the same evdev+8 mapping as the guest XKB layout. Xvfb owns
 * repeat. Never turn a lost record into a stuck modifier or forward F12. */
static int input(void) {
  struct input_event events[128];
  ssize_t bytes = read(keys, events, sizeof events);
  if (bytes < 0 && (errno == EAGAIN || errno == EINTR))
    return 0;
  if (bytes <= 0 || bytes % sizeof *events)
    return -1;
  for (size_t i = 0; i < (size_t)bytes / sizeof *events; i++) {
    const struct input_event *e = &events[i];
    if (e->type == EV_SYN && e->code == SYN_DROPPED)
      return -1;
    if (e->type != EV_KEY || e->value == 2)
      continue;
    unsigned key = e->code + 8;
    if (!e->code || key >= sizeof held || (e->value != 0 && e->value != 1))
      return -1;
    if (e->code == KEY_F12 && e->value)
      return 1;
    if (held[key] == e->value)
      continue;
    if (!XTestFakeKeyEvent(display, key, e->value, CurrentTime))
      return -1;
    held[key] = e->value;
  }
  XFlush(display);
  return 0;
}

static int release_keys(void) {
  int ok = 1;
  for (unsigned key = 8; key < sizeof held; key++) {
    if (held[key] && !XTestFakeKeyEvent(display, key, False, CurrentTime))
      ok = 0;
    held[key] = 0;
  }
  XSync(display, False);
  return ok && !x_error;
}

/* No X window manager. Require the one full-screen, mapped winit window,
 * then deliver a real FocusIn before accepting keyboard input. */
static int focus(Window root) {
  Window parent, tree, *children, target = None;
  unsigned count;
  if (!XQueryTree(display, root, &tree, &parent, &children, &count))
    return 0;
  for (unsigned i = 0; i < count; i++) {
    XWindowAttributes a;
    if (XGetWindowAttributes(display, children[i], &a) &&
        a.map_state == IsViewable && a.class == InputOutput && a.width == SW &&
        a.height == SH) {
      if (target) {
        target = None;
        break;
      }
      target = children[i];
    }
  }
  XFree(children);
  if (!target)
    return 0;
  /* Watch after the transfer: moving focus away from PointerRoot can
   * generate a transient FocusOut on a window beneath the pointer. */
  XSetInputFocus(display, target, RevertToParent, CurrentTime);
  XSelectInput(display, target, StructureNotifyMask | FocusChangeMask);
  Window actual;
  int revert;
  return XGetInputFocus(display, &actual, &revert) && actual == target &&
         !x_error;
}

static XImage *previous;
static const char *session(void) {
  /* Do not let Xlib interpret arbitrary transport, host or screen names. */
  const char *name = getenv("DISPLAY"), *auth = getenv("XAUTHORITY");
  if (!name || *name != ':' || !name[1] || strlen(name) > 6 ||
      name[1 + strspn(name + 1, "0123456789")] || !auth || *auth != '/' ||
      !auth[1])
    return "expected local guest Xvfb";
  char local[16];
  snprintf(local, sizeof local, "unix/%s", name);

  struct fb_fix_screeninfo f = {0};
  struct fb_var_screeninfo v = {0};
  fb = open("/dev/fb0", O_RDWR | O_CLOEXEC);
  if (fb < 0 || ioctl(fb, FBIOGET_FSCREENINFO, &f) ||
      ioctl(fb, FBIOGET_VSCREENINFO, &v) || !geometry(f, v))
    return "unsupported framebuffer";
  int version;
  uint32_t bits[4] = {0};
  keys = open("/dev/input/event0", O_RDONLY | O_NONBLOCK | O_CLOEXEC);
  if (keys < 0 || ioctl(keys, EVIOCGVERSION, &version) ||
      version != EV_VERSION ||
      ioctl(keys, EVIOCGBIT(EV_KEY, sizeof bits), bits) != sizeof bits ||
      !(bits[0] & (1u << KEY_ENTER)) || !(bits[0] & (1u << KEY_A)) ||
      !(bits[KEY_F12 / 32] & (1u << (KEY_F12 % 32))))
    return "keyboard unavailable";
  vt = open("/dev/tty1", O_RDWR | O_CLOEXEC);
  if (vt < 0 || tcgetattr(vt, &console) || tcgetattr(0, &slave))
    return "expected interactive terminal";

  XSetErrorHandler(protocol_error);
  XSetIOErrorHandler(disconnected);
  display = XOpenDisplay(local);
  int base, event, error, major, minor;
  if (!display || DisplayWidth(display, 0) != SW ||
      DisplayHeight(display, 0) != SH || DefaultDepth(display, 0) != 24 ||
      !XDamageQueryExtension(display, &base, &error) ||
      !XTestQueryExtension(display, &event, &error, &major, &minor))
    return "expected 1280x800x24 Xvfb with DAMAGE and XTEST";
  Window root = DefaultRootWindow(display);
  if (!focus(root))
    return "cannot focus desktop";
  Damage damage = XDamageCreate(display, root, XDamageReportNonEmpty);
  if (!damage || x_error)
    return "cannot watch desktop";

  struct termios raw = slave;
  cfmakeraw(&raw);
  if (tcsetattr(0, TCSAFLUSH, &raw))
    return "cannot suspend terminal echo";
  active = 1;
  if (!snapshot())
    return "screen snapshot failed";

  struct pollfd fds[] = {{keys, POLLIN, 0},
                         {0, POLLIN, 0},
                         {ConnectionNumber(display), POLLIN, 0}};
  int dirty = 1;
  int64_t next = 0;
  while (!stopped) {
    while (XPending(display)) {
      XEvent e;
      XNextEvent(display, &e);
      if (e.type == base + XDamageNotify)
        dirty = 1;
      if (e.type == UnmapNotify || e.type == DestroyNotify ||
          e.type == FocusOut)
        return "lost desktop";
    }
    if (x_error)
      return "X11 error";
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t))
      return "clock unavailable";
    int64_t now = (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
    if (dirty && now >= next) {
      /* Subtract before the readback so damage during capture is not lost. */
      XDamageSubtract(display, damage, None, None);
      XImage *im = XGetImage(display, root, 0, 0, SW, SH, AllPlanes, ZPixmap);
      if (x_error || !blit(im, previous)) {
        if (im)
          XDestroyImage(im);
        return "screen update failed";
      }
      if (previous)
        XDestroyImage(previous);
      else
        fputs("niri-fb: ready\n", stderr);
      previous = im;
      next = now + 33;
      dirty = 0;
    }
    /* Always service input between captures, even on a slow guest. */
    if (poll(fds, 3, dirty ? (int)(next - now) : 25) < 0) {
      if (errno == EINTR)
        continue;
      return "poll failed";
    }
    for (int i = 0; i < 3; i++)
      if (fds[i].revents & (POLLERR | POLLHUP | POLLNVAL))
        return "endpoint closed";
    if (fds[1].revents & POLLIN) {
      char discard[4096];
      ssize_t n = read(0, discard, sizeof discard);
      if (!n || (n < 0 && errno != EINTR && errno != EAGAIN))
        return "terminal relay failed";
    }
    if (fds[0].revents & POLLIN) {
      int result = input();
      if (result > 0)
        return NULL;
      if (result < 0)
        return "keyboard input failed";
    }
  }
  return "session interrupted";
}

int main(int argc, char **argv) {
  (void)argv;
  signal(SIGINT, stop);
  signal(SIGTERM, stop);
  signal(SIGHUP, stop);
  signal(SIGQUIT, stop);
  signal(SIGPIPE, SIG_IGN);
  const char *error = argc == 1 ? session() : "unexpected arguments";
  if (display && !release_keys())
    error = "X11 input cleanup failed";
  if (!restore())
    error = "restore failed";
  if (previous)
    XDestroyImage(previous);
  if (display)
    XCloseDisplay(display);
  if (error)
    fprintf(stderr, "niri-fb: %s\n", error);
  return error != NULL;
}
