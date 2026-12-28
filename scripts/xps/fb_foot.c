/* Single-client Wayland server for the Form RAM guest. No display socket,
 * GPU, host-facing IPC, window manager, clipboard or general seat policy. */
#define _GNU_SOURCE
#include "xdg.h"
#include <errno.h>
#include <fcntl.h>
#include <linux/fb.h>
#include <linux/input.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#include <wayland-server.h>
#include <xkbcommon/xkbcommon.h>

#define MAX_WIDTH 1280
#define MAX_HEIGHT 800
static int fb, keys, vt, width, height, pitch, swap_rb;
static uint32_t *saved;
static struct termios slave, console;
static int active;
static pid_t child;
static volatile sig_atomic_t interrupted;
static void stop(int sig) { interrupted = 1; }

/* The outer script(1) may still be relaying VT input to our PTY. Both
 * cursors must be flushed so typing in Foot never executes in that shell. */
static int restore(void) {
  if (!active)
    return 0;
  active = 0;
  int error = 0;
  for (int y = 0; y < height; y++)
    if (pwrite(fb, saved + y * width, width * 4, y * pitch) != width * 4)
      error = 1;
  if (tcsetattr(vt, TCSAFLUSH, &console))
    error = 1;
  if (tcsetattr(0, TCSAFLUSH, &slave))
    error = 1;
  return error;
}

static void require(int ok, const char *what) {
  if (ok)
    return;
  restore();
  if (child > 0) {
    kill(child, SIGTERM);
    waitpid(child, NULL, 0);
  }
  fprintf(stderr, "desk: %s\n", what);
  exit(1);
}

static void devices(void) {
  struct fb_fix_screeninfo f;
  struct fb_var_screeninfo v;
  fb = open("/dev/fb0", O_RDWR | O_CLOEXEC);
  require(fb >= 0 && !ioctl(fb, FBIOGET_FSCREENINFO, &f) &&
              !memcmp(f.id, "FormFB", 7) && f.type == FB_TYPE_PACKED_PIXELS &&
              f.visual == FB_VISUAL_TRUECOLOR &&
              !ioctl(fb, FBIOGET_VSCREENINFO, &v) && v.xres >= 640 &&
              v.xres <= 4096 && v.yres >= 480 && v.yres <= 2160 && !v.xoffset &&
              !v.yoffset && v.bits_per_pixel == 32 && !v.grayscale &&
              !v.nonstd && !v.transp.length && !v.red.msb_right &&
              !v.green.msb_right && !v.blue.msb_right && v.red.length == 8 &&
              v.green.length == 8 && v.blue.length == 8 &&
              v.green.offset == 8 &&
              ((v.red.offset == 16 && !v.blue.offset) ||
               (v.blue.offset == 16 && !v.red.offset)) &&
              f.line_length >= v.xres * 4 && f.line_length <= 16384 &&
              f.line_length % 4 == 0 && f.smem_len == f.line_length * v.yres,
          "unsupported framebuffer");
  width = v.xres < MAX_WIDTH ? (int)v.xres : MAX_WIDTH;
  height = v.yres < MAX_HEIGHT ? (int)v.yres : MAX_HEIGHT;
  pitch = f.line_length;
  swap_rb = !v.red.offset;
  int version;
  uint32_t bits = 0;
  keys = open("/dev/input/event0", O_RDONLY | O_NONBLOCK | O_CLOEXEC);
  require(keys >= 0 && !ioctl(keys, EVIOCGVERSION, &version) &&
              version == EV_VERSION &&
              ioctl(keys, EVIOCGBIT(EV_KEY, 4), &bits) == 4 &&
              (bits & (1u << KEY_ENTER)) && (bits & (1u << KEY_A)),
          "keyboard unavailable");
  vt = open("/dev/tty1", O_RDWR | O_CLOEXEC);
  require(vt >= 0 && !tcgetattr(vt, &console) && !tcgetattr(0, &slave),
          "expected interactive console");
  saved = malloc(width * height * 4);
  require(saved != NULL, "screen allocation failed");
  for (int y = 0; y < height; y++)
    require(pread(fb, saved + y * width, width * 4, y * pitch) == width * 4,
            "screen read failed");
  struct termios raw = slave;
  cfmakeraw(&raw);
  require(!tcsetattr(0, TCSAFLUSH, &raw), "cannot suspend terminal echo");
  active = 1;
}

typedef struct wl_resource Resource;
#define ARGS struct wl_client *client, Resource *r
static struct wl_display *display;
static Resource *surface, *xdg, *top, *output, *callback, *buffer, *keyboard;
static uint32_t configure;
static int ready, visible, disconnected;
static void gone(struct wl_listener *l, void *p) { disconnected = 1; }
static void clear(Resource *r) {
  Resource **slot = wl_resource_get_user_data(r);
  if (slot)
    *slot = NULL;
}
static Resource *make(struct wl_client *client, const struct wl_interface *type,
                      int version, unsigned id, const void *impl,
                      Resource **slot) {
  Resource *r = wl_resource_create(client, type, version, id);
  require(r && (!slot || !*slot), "unexpected Wayland resource");
  wl_resource_set_implementation(r, impl, slot, clear);
  if (slot)
    *slot = r;
  return r;
}
static void destroy(ARGS) { wl_resource_destroy(r); }
static void noop(ARGS) {}
static void pair(ARGS, int x, int y) {}
static void text(ARGS, const char *s) {}
static void obj(ARGS, Resource *o) {}
static void rect(ARGS, int x, int y, int w, int h) {}
static void scale(ARGS, int n) { require(n == 1, "unexpected buffer scale"); }

static struct xkb_state *state;
static int map_fd;
static uint32_t map_size;
static void keymap(void) {
  struct stat st;
  map_fd = open("/etc/desk/keymap", O_RDONLY | O_CLOEXEC);
  require(map_fd >= 0 && !fstat(map_fd, &st) && st.st_size > 0 &&
              st.st_size <= 1 << 20,
          "missing keyboard map");
  map_size = st.st_size;
  char *data = mmap(NULL, map_size, PROT_READ, MAP_PRIVATE, map_fd, 0);
  struct xkb_context *ctx = xkb_context_new(XKB_CONTEXT_NO_DEFAULT_INCLUDES |
                                            XKB_CONTEXT_NO_ENVIRONMENT_NAMES);
  require(ctx && data != MAP_FAILED && !data[map_size - 1], "invalid keymap");
  struct xkb_keymap *map = xkb_keymap_new_from_string(
      ctx, data, XKB_KEYMAP_FORMAT_TEXT_V1, XKB_KEYMAP_COMPILE_NO_FLAGS);
  require(map && (state = xkb_state_new(map)), "cannot parse keymap");
  munmap(data, map_size);
  xkb_keymap_unref(map);
  xkb_context_unref(ctx);
}
static void modifiers(void) {
  wl_keyboard_send_modifiers(
      keyboard, wl_display_next_serial(display),
      xkb_state_serialize_mods(state, XKB_STATE_MODS_DEPRESSED),
      xkb_state_serialize_mods(state, XKB_STATE_MODS_LATCHED),
      xkb_state_serialize_mods(state, XKB_STATE_MODS_LOCKED),
      xkb_state_serialize_layout(state, XKB_STATE_LAYOUT_EFFECTIVE));
}
static void focus(void) {
  if (keyboard && visible && surface) {
    struct wl_array empty;
    wl_array_init(&empty);
    wl_keyboard_send_enter(keyboard, wl_display_next_serial(display), surface,
                           &empty);
    modifiers();
  }
}
static const struct wl_keyboard_interface kb = {.release = destroy};
static void get_keyboard(ARGS, unsigned id) {
  int version = wl_resource_get_version(r);
  make(client, &wl_keyboard_interface, version, id, &kb, &keyboard);
  wl_keyboard_send_keymap(keyboard, WL_KEYBOARD_KEYMAP_FORMAT_XKB_V1, map_fd,
                          map_size);
  if (version >= 4)
    wl_keyboard_send_repeat_info(keyboard, 25, 550);
  focus();
}
static const struct wl_seat_interface seat = {.get_keyboard = get_keyboard,
                                              .release = destroy};
static void input(void) {
  /* Discard duplicate PTY input. Only the evdev stream reaches wl_keyboard. */
  struct pollfd tty = {.fd = 0, .events = POLLIN};
  char discard[4096];
  if (poll(&tty, 1, 0) > 0 && (tty.revents & POLLIN))
    require(read(0, discard, sizeof discard) >= 0, "terminal relay failed");
  if (!visible || !keyboard || !surface)
    return;
  struct input_event ev[128];
  ssize_t bytes = read(keys, ev, sizeof ev);
  if (bytes < 0 && (errno == EAGAIN || errno == EINTR))
    return;
  require(bytes > 0 && bytes % sizeof(*ev) == 0, "keyboard read failed");
  for (size_t i = 0; i < (size_t)bytes / sizeof(*ev); i++) {
    struct input_event *e = &ev[i];
    require(e->type != EV_SYN || e->code != SYN_DROPPED, "lost keyboard input");
    if (e->type != EV_KEY || e->value == 2)
      continue; /* Foot implements repeat from repeat_info. */
    uint32_t ms = e->time.tv_sec * 1000u + e->time.tv_usec / 1000;
    wl_keyboard_send_key(keyboard, wl_display_next_serial(display), ms, e->code,
                         e->value ? WL_KEYBOARD_KEY_STATE_PRESSED
                                  : WL_KEYBOARD_KEY_STATE_RELEASED);
    if (xkb_state_update_key(state, e->code + 8,
                             e->value ? XKB_KEY_DOWN : XKB_KEY_UP))
      modifiers();
  }
}

static const struct xdg_toplevel_interface ti = {.destroy = destroy,
                                                 .set_title = text,
                                                 .set_app_id = text,
                                                 .set_min_size = pair,
                                                 .set_max_size = pair};
static void toplevel(ARGS, unsigned id) {
  make(client, &xdg_toplevel_interface, 1, id, &ti, &top);
}
static void ack(ARGS, unsigned serial) {
  require(configure && serial == configure, "bad configure serial");
  ready = 1;
}
static const struct xdg_surface_interface xi = {.destroy = destroy,
                                                .get_toplevel = toplevel,
                                                .set_window_geometry = rect,
                                                .ack_configure = ack};
static void role(ARGS, unsigned id, Resource *s) {
  make(client, &xdg_surface_interface, 1, id, &xi, &xdg);
  surface = s;
  wl_resource_set_user_data(s, &surface);
}
static const struct xdg_wm_base_interface wm = {.destroy = destroy,
                                                .get_xdg_surface = role};

/* Foot renders opaque XRGB/ARGB rows at output scale one. Only write the
 * damaged band, respecting both independent strides and the GOP byte order. */
static int first = MAX_HEIGHT, last;
static void damage(ARGS, int x, int y, int w, int h) {
  if (r != surface || y < 0 || y >= height || h <= 0)
    return;
  int end = h > height - y ? height : y + h;
  if (y < first)
    first = y;
  if (end > last)
    last = end;
}
static void paint(void) {
  struct wl_shm_buffer *b = wl_shm_buffer_get(buffer);
  require(b && ready && wl_shm_buffer_get_width(b) == width &&
              wl_shm_buffer_get_height(b) == height &&
              (wl_shm_buffer_get_format(b) == WL_SHM_FORMAT_ARGB8888 ||
               wl_shm_buffer_get_format(b) == WL_SHM_FORMAT_XRGB8888),
          "unsupported Foot buffer");
  int stride = wl_shm_buffer_get_stride(b);
  require(stride >= width * 4 && stride % 4 == 0, "invalid buffer stride");
  if (!visible || first >= last) {
    first = 0;
    last = height;
  }
  wl_shm_buffer_begin_access(b);
  const uint8_t *data = wl_shm_buffer_get_data(b);
  require(data && (uintptr_t)data % 4 == 0, "unaligned buffer");
  for (int y = first; y < last; y++) {
    const uint32_t *src = (const uint32_t *)(data + (size_t)y * stride);
    uint32_t row[MAX_WIDTH];
    for (int x = 0; x < width; x++) {
      uint32_t pixel = src[x] & 0xffffff;
      row[x] = swap_rb ? ((pixel & 255) << 16 | (pixel & 0xff00) | pixel >> 16)
                       : pixel;
    }
    require(pwrite(fb, row, width * 4, y * pitch) == width * 4,
            "screen write failed");
  }
  wl_shm_buffer_end_access(b);
  first = MAX_HEIGHT;
  last = 0;
  if (!visible) {
    visible = 1;
    focus();
  }
}
static void drop_buffer(struct wl_listener *l, void *p) {
  wl_list_remove(&l->link);
  buffer = NULL;
}
static struct wl_listener pending = {.notify = drop_buffer};
static void attach(ARGS, Resource *b, int x, int y) {
  if (r != surface)
    return;
  if (buffer)
    drop_buffer(&pending, NULL);
  if ((buffer = b))
    wl_resource_add_destroy_listener(b, &pending);
}
static void frame(ARGS, unsigned id) {
  require(r == surface, "unexpected frame callback");
  make(client, &wl_callback_interface, 1, id, NULL, &callback);
}
static void commit(ARGS) {
  if (r != surface)
    return;
  if (!configure) {
    require(top && xdg && !buffer, "unexpected initial commit");
    uint32_t flags[] = {XDG_TOPLEVEL_STATE_ACTIVATED,
                        XDG_TOPLEVEL_STATE_FULLSCREEN};
    struct wl_array states = {.data = flags, .size = sizeof flags};
    configure = wl_display_next_serial(display);
    xdg_toplevel_send_configure(top, width, height, &states);
    xdg_surface_send_configure(xdg, configure);
    if (output)
      wl_surface_send_enter(r, output);
    return;
  }
  if (buffer) {
    paint();
    wl_buffer_send_release(buffer);
    drop_buffer(&pending, NULL);
  }
  if (callback) {
    struct timespec now;
    require(!clock_gettime(CLOCK_MONOTONIC, &now), "clock unavailable");
    wl_callback_send_done(callback, now.tv_sec * 1000u + now.tv_nsec / 1000000);
    wl_resource_destroy(callback);
  }
}
static const struct wl_surface_interface si = {.destroy = destroy,
                                               .attach = attach,
                                               .damage = damage,
                                               .frame = frame,
                                               .set_opaque_region = obj,
                                               .set_input_region = obj,
                                               .commit = commit,
                                               .set_buffer_scale = scale,
                                               .damage_buffer = damage};
static void new_surface(ARGS, unsigned id) {
  make(client, &wl_surface_interface, wl_resource_get_version(r), id, &si,
       NULL);
}
static const struct wl_region_interface region = {
    .destroy = destroy, .add = rect, .subtract = rect};
static void new_region(ARGS, unsigned id) {
  make(client, &wl_region_interface, 1, id, &region, NULL);
}
static const struct wl_compositor_interface compositor = {
    .create_surface = new_surface, .create_region = new_region};
static const struct wl_subsurface_interface sub = {.destroy = destroy,
                                                   .set_position = pair,
                                                   .place_above = obj,
                                                   .place_below = obj,
                                                   .set_sync = noop,
                                                   .set_desync = noop};
static void subsurface(ARGS, unsigned id, Resource *s, Resource *p) {
  make(client, &wl_subsurface_interface, 1, id, &sub, NULL);
}
static const struct wl_subcompositor_interface subs = {
    .destroy = destroy, .get_subsurface = subsurface};
static const struct wl_data_device_interface device = {.release = destroy};
static void get_device(ARGS, unsigned id, Resource *s) {
  make(client, &wl_data_device_interface, wl_resource_get_version(r), id,
       &device, NULL);
}
static const struct wl_data_device_manager_interface manager = {
    .get_data_device = get_device};
static const struct wl_output_interface screen = {.release = destroy};
struct global {
  const struct wl_interface *type;
  int version;
  const void *impl;
};
static struct global globals[] = {
    {&wl_compositor_interface, 4, &compositor},
    {&wl_subcompositor_interface, 1, &subs},
    {&wl_data_device_manager_interface, 3, &manager},
    {&xdg_wm_base_interface, 1, &wm},
    {&wl_output_interface, 4, &screen},
    {&wl_seat_interface, 7, &seat}};
static void bind_global(struct wl_client *c, void *data, unsigned v,
                        unsigned id) {
  const struct global *g = data;
  Resource *r =
      make(c, g->type, v, id, g->impl, g->impl == &screen ? &output : NULL);
  if (g->impl == &screen) {
    wl_output_send_geometry(r, 0, 0, width * 254 / 960, height * 254 / 960, 0,
                            "Form", "GOP", 0);
    wl_output_send_mode(r, WL_OUTPUT_MODE_CURRENT | WL_OUTPUT_MODE_PREFERRED,
                        width, height, 60000);
    if (v >= 2)
      wl_output_send_scale(r, 1);
    if (v >= 4)
      wl_output_send_name(r, "FormFB");
    if (v >= 2)
      wl_output_send_done(r);
  } else if (g->impl == &seat) {
    wl_seat_send_capabilities(r, WL_SEAT_CAPABILITY_KEYBOARD);
    if (v >= 2)
      wl_seat_send_name(r, "seat0");
  }
}

static void launch(int fd) {
  char socket[40];
  snprintf(socket, sizeof socket, "WAYLAND_SOCKET=%d", fd);
  char *env[] = {socket,
                 "WAYLAND_DISPLAY=invalid",
                 "XDG_RUNTIME_DIR=/tmp",
                 "FORM_DESK=1",
                 "LANG=C",
                 "LC_CTYPE=C.UTF-8",
                 "XCOMPOSEFILE=/etc/desk/empty",
                 "FONTCONFIG_FILE=/etc/desk/fonts.conf",
                 "HOME=/tmp",
                 "TMPDIR=/tmp",
                 "PATH=/usr/bin:/bin",
                 "SHELL=/usr/bin/bash",
                 "PS1=foot> ",
                 "HISTFILE=/dev/null",
                 "INPUTRC=/dev/null",
                 "EDITOR=nano",
                 NULL};
  char *args[] = {"foot",        "-c",     "/etc/desk/foot.ini",
                  "-d",          "error",  "/usr/bin/bash",
                  "--noprofile", "--norc", "-i",
                  NULL};
  execve("/usr/bin/foot", args, env);
  _exit(127);
}
int main(void) {
  /* A nested instance would consume the same evdev keys in both shells. */
  require(!getenv("FORM_DESK"), "already inside desk");
  signal(SIGINT, stop);
  signal(SIGTERM, stop);
  signal(SIGHUP, stop);
  devices();
  keymap();
  int fd[2];
  require(!socketpair(AF_UNIX, SOCK_STREAM, 0, fd), "socketpair unavailable");
  child = fork();
  require(child >= 0, "cannot start Foot");
  if (!child) {
    close(fd[0]);
    launch(fd[1]);
  }
  close(fd[1]);
  display = wl_display_create();
  require(display && !wl_display_init_shm(display), "Wayland unavailable");
  for (size_t i = 0; i < sizeof globals / sizeof(*globals); i++) {
    struct global *g = &globals[i];
    require(wl_global_create(display, g->type, g->version, g, bind_global) !=
                NULL,
            "cannot advertise global");
  }
  struct wl_client *client = wl_client_create(display, fd[0]);
  require(client != NULL, "cannot attach Foot");
  struct wl_listener listener = {.notify = gone};
  wl_client_add_destroy_listener(client, &listener);
  while (!disconnected) {
    require(!interrupted, "session interrupted");
    require(!wl_event_loop_dispatch(wl_display_get_event_loop(display), 16) ||
                errno == EINTR,
            "Wayland dispatch failed");
    if (disconnected)
      break;
    input();
    wl_display_flush_clients(display);
  }
  int status;
  require(waitpid(child, &status, 0) == child, "Foot wait failed");
  child = 0;
  require(!restore(), "terminal restore failed");
  require(visible && WIFEXITED(status), "Foot exited without a session");
  return WEXITSTATUS(status);
}
