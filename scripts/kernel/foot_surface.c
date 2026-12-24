#include "xdg.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#include <wayland-server.h>
#define CHECK(x)                                                               \
  do {                                                                         \
    if (!(x)) {                                                                \
      perror(#x);                                                              \
      exit(1);                                                                 \
    }                                                                          \
  } while (0)
#define R struct wl_resource
#define ARGS struct wl_client *c, R *r
static R *main_surface, *xdg, *top, *buffer, *callback, *output;
static int configured, titled, received;
static const char *text;
static R *make(struct wl_client *c, const struct wl_interface *i, int v,
               unsigned id, const void *impl) {
  R *r = wl_resource_create(c, i, v, id);
  CHECK(r);
  wl_resource_set_implementation(r, impl, NULL, NULL);
  return r;
}
static void destroy(ARGS) { wl_resource_destroy(r); }
static void noop(ARGS) {}
static void rect(ARGS, int x, int y, int w, int h) {}
static void obj(ARGS, R *a) {}
static void num(ARGS, int n) {}
static void pair(ARGS, int x, int y) {}
static void str(ARGS, const char *s) {}
// OSC title can arrive before or after the frame.
static void title(ARGS, const char *s) {
  if (!strcmp(s, text)) {
    titled = 1;
    if (received)
      xdg_toplevel_send_close(top);
  }
}
static const struct xdg_toplevel_interface ti = {.destroy = destroy,
                                                 .set_title = title,
                                                 .set_app_id = str,
                                                 .set_min_size = pair,
                                                 .set_max_size = pair};
static void toplevel(ARGS, unsigned id) {
  top = make(c, &xdg_toplevel_interface, 1, id, &ti);
}
static void ack(ARGS, unsigned serial) {
  CHECK(serial == 1);
  configured = 2;
}
static const struct xdg_surface_interface xi = {.destroy = destroy,
                                                .get_toplevel = toplevel,
                                                .set_window_geometry = rect,
                                                .ack_configure = ack};
static void role(ARGS, unsigned id, R *s) {
  main_surface = s;
  xdg = make(c, &xdg_surface_interface, 1, id, &xi);
}
static const struct xdg_wm_base_interface wi = {.destroy = destroy,
                                                .get_xdg_surface = role};
static void attach(ARGS, R *b, int x, int y) {
  if (r == main_surface)
    buffer = b;
}
static void frame(ARGS, unsigned id) {
  CHECK(r == main_surface && !callback);
  callback = make(c, &wl_callback_interface, 1, id, NULL);
}
static void commit(ARGS) {
  if (r != main_surface)
    return;
  if (!configured) {
    struct wl_array a;
    wl_array_init(&a);
    xdg_toplevel_send_configure(top, 480, 240, &a);
    xdg_surface_send_configure(xdg, 1);
    configured = 1;
    if (output)
      wl_surface_send_enter(r, output);
    return;
  }
  if (buffer) {
    struct wl_shm_buffer *b = wl_shm_buffer_get(buffer);
    CHECK(b && configured == 2);
    int w = wl_shm_buffer_get_width(b), h = wl_shm_buffer_get_height(b),
        stride = wl_shm_buffer_get_stride(b);
    CHECK(w > 0 && h > 0 && stride >= 4 * w &&
          wl_shm_buffer_get_format(b) <= 1);
    wl_shm_buffer_begin_access(b);
    unsigned hash = 2166136261u, count = 0;
    unsigned char *p = wl_shm_buffer_get_data(b);
    for (int y = 0; y < h; y++)
      for (int x = 0; x < w; x++) {
        unsigned pixel = ((unsigned *)(p + y * stride))[x] & 0xffffff;
        hash = (hash ^ pixel) * 16777619u;
        count +=
            pixel != (((unsigned *)(p + (h / 2) * stride))[w / 2] & 0xffffff);
      }
    wl_shm_buffer_end_access(b);
    wl_buffer_send_release(buffer);
    buffer = NULL;
    // Ignore a blank terminal with just the cursor.
    if (count > 300 && !received) {
      printf("%s %dx%d %08x\n", text, w, h, hash);
      fflush(stdout);
      received = 1;
      if (titled)
        xdg_toplevel_send_close(top);
    }
  }
  if (callback) {
    wl_callback_send_done(callback, 1);
    wl_resource_destroy(callback);
    callback = NULL;
  }
}
static const struct wl_surface_interface si = {.destroy = destroy,
                                               .attach = attach,
                                               .damage = rect,
                                               .frame = frame,
                                               .set_opaque_region = obj,
                                               .set_input_region = obj,
                                               .commit = commit,
                                               .set_buffer_scale = num,
                                               .damage_buffer = rect};
static void surface(ARGS, unsigned id) {
  make(c, &wl_surface_interface, 4, id, &si);
}
static const struct wl_region_interface ri = {
    .destroy = destroy, .add = rect, .subtract = rect};
static void region(ARGS, unsigned id) {
  make(c, &wl_region_interface, 1, id, &ri);
}
static const struct wl_compositor_interface ci = {.create_surface = surface,
                                                  .create_region = region};
static const struct wl_subsurface_interface sub = {.destroy = destroy,
                                                   .set_position = pair,
                                                   .place_above = obj,
                                                   .place_below = obj,
                                                   .set_sync = noop,
                                                   .set_desync = noop};
static void subsurface(ARGS, unsigned id, R *s, R *p) {
  make(c, &wl_subsurface_interface, 1, id, &sub);
}
static const struct wl_subcompositor_interface subi = {
    .destroy = destroy, .get_subsurface = subsurface};
static const struct wl_output_interface oi = {.release = destroy};
static const struct wl_seat_interface seat = {.release = destroy};
#define GLOBAL(name, ver, impl)                                                \
  CHECK(wl_global_create(d, &name##_interface, ver, (void *)&impl, bind_##name))
#define BIND(name)                                                             \
  static void bind_##name(struct wl_client *c, void *data, unsigned v,         \
                          unsigned id) {                                       \
    make(c, &name##_interface, v, id, data);                                   \
  }
static const struct wl_data_device_interface device = {.release = destroy};
static void get_device(ARGS, unsigned id, R *s) {
  make(c, &wl_data_device_interface, wl_resource_get_version(r), id, &device);
}
static const struct wl_data_device_manager_interface manager = {
    .get_data_device = get_device};
BIND(wl_data_device_manager)
BIND(wl_compositor)
BIND(wl_subcompositor)
BIND(xdg_wm_base)

static void bind_wl_output(struct wl_client *c, void *data, unsigned v,
                           unsigned id) {
  output = make(c, &wl_output_interface, v, id, data);
  wl_output_send_geometry(output, 0, 0, 270, 200, 0, "test", "screen", 0);
  wl_output_send_mode(output, 3, 1024, 768, 60000);
  wl_output_send_scale(output, 1);
  if (v >= 4) {
    wl_output_send_name(output, "TEST");
    wl_output_send_description(output, "Test");
  }
  wl_output_send_done(output);
}
static void bind_wl_seat(struct wl_client *c, void *data, unsigned v,
                         unsigned id) {
  R *s = make(c, &wl_seat_interface, v, id, data);
  wl_seat_send_capabilities(s, 0);
  wl_seat_send_name(s, "test");
}
static int disconnected;
static void gone(struct wl_listener *l, void *p) { disconnected = 1; }
int main(int argc, char **argv) {
  CHECK(argc == 2);
  text = argv[1];
  int fd[2];
  CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, fd));
  pid_t pid = fork();
  CHECK(pid >= 0);
  if (!pid) {
    close(fd[0]);
    char n[32];
    snprintf(n, sizeof n, "%d", fd[1]);
    setenv("WAYLAND_SOCKET", n, 1);
    /* No speculative 512 MiB scrollback pool on either side of the comparison. */
    execl("/usr/bin/foot", "foot", "-c", getenv("FOOT_CONFIG"), "-o",
          "workers=1", "-o", "tweak.max-shm-pool-size-mb=0", "-o",
          "csd.preferred=none", "--hold", "/bin/sh", "-c",
          "test -t 0 && test -t 1 && printf '%s\\033]2;%s\\007' \"$1\" \"$1\"",
          "sh", text, NULL);
    perror("foot");
    _exit(1);
  }
  close(fd[1]);
  struct wl_display *d = wl_display_create();
  CHECK(d && !wl_display_init_shm(d));
  GLOBAL(wl_data_device_manager, 3, manager);
  GLOBAL(wl_compositor, 4, ci);
  GLOBAL(wl_subcompositor, 1, subi);
  GLOBAL(xdg_wm_base, 1, wi);
  GLOBAL(wl_output, 4, oi);
  GLOBAL(wl_seat, 7, seat);
  struct wl_client *c = wl_client_create(d, fd[0]);
  CHECK(c);
  struct wl_listener listener = {.notify = gone};
  wl_client_add_destroy_listener(c, &listener);
  while (!disconnected) {
    CHECK(!wl_event_loop_dispatch(wl_display_get_event_loop(d), 1000));
    wl_display_flush_clients(d);
  }
  int status;
  CHECK(waitpid(pid, &status, 0) == pid && status == 0 && received && titled);
}
