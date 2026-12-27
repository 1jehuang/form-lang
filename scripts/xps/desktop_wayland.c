/* Disposable guest only. One private v1 surface, one full repaint, no shell. */
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#include <pixman.h>
#include <wayland-client.h>
#include <wayland-server.h>

enum { WIDTH = 64, HEIGHT = 32, STRIDE = WIDTH * 4, SIZE = HEIGHT * STRIDE,
       FRAME_MS = 1234 };
static const char *role = "server";

static _Noreturn void fail(const char *what, int error)
{
    fprintf(stderr, "WAYLAND %s: %s%s%s\n", role, what, error ? ": " : "",
            error ? strerror(error) : "");
    _exit(1);
}
#define CHECK(expr) do { if (!(expr)) fail(#expr, 0); } while (0)
#define SYS(expr) do { if ((expr) < 0) fail(#expr, errno); } while (0)

static void timeout(int sig)
{
    (void)sig;
    static const char msg[] = "WAYLAND timeout\n";
    ssize_t ignored = write(STDERR_FILENO, msg, sizeof(msg) - 1);
    (void)ignored;
    _exit(2);
}

/* Server state lives only for this fixed, single-client request sequence. */
static struct wl_resource *surface, *pending, *frame;
static bool damaged, presented;

static void attach(struct wl_client *c, struct wl_resource *s,
                   struct wl_resource *b, int32_t x, int32_t y)
{
    (void)c;
    CHECK(s == surface && b && !pending && !x && !y);
    pending = b;
}

static void damage(struct wl_client *c, struct wl_resource *s,
                   int32_t x, int32_t y, int32_t w, int32_t h)
{
    (void)c;
    CHECK(s == surface && !x && !y && w == WIDTH && h == HEIGHT);
    damaged = true;
}

static void request_frame(struct wl_client *c, struct wl_resource *s, uint32_t id)
{
    CHECK(s == surface && !frame);
    frame = wl_resource_create(c, &wl_callback_interface, 1, id);
    CHECK(frame);
}

static void commit(struct wl_client *c, struct wl_resource *s)
{
    (void)c;
    CHECK(s == surface && pending && frame && damaged && !presented);
    struct wl_shm_buffer *b = wl_shm_buffer_get(pending);
    CHECK(b && wl_shm_buffer_get_format(b) == WL_SHM_FORMAT_ARGB8888);
    CHECK(wl_shm_buffer_get_width(b) == WIDTH &&
          wl_shm_buffer_get_height(b) == HEIGHT &&
          wl_shm_buffer_get_stride(b) == STRIDE);

    uint32_t output[HEIGHT][WIDTH] = {0};
    wl_shm_buffer_begin_access(b);
    pixman_image_t *src = pixman_image_create_bits(PIXMAN_a8r8g8b8, WIDTH, HEIGHT,
                                                  wl_shm_buffer_get_data(b), STRIDE);
    pixman_image_t *dst = pixman_image_create_bits(PIXMAN_a8r8g8b8, WIDTH, HEIGHT,
                                                  &output[0][0], STRIDE);
    CHECK(src && dst);
    pixman_image_composite32(PIXMAN_OP_SRC, src, NULL, dst, 0, 0, 0, 0, 0, 0,
                             WIDTH, HEIGHT);
    pixman_image_unref(src);
    pixman_image_unref(dst);
    wl_shm_buffer_end_access(b);
    for (unsigned y = 0; y < HEIGHT; ++y) {
        for (unsigned x = 0; x < WIDTH; ++x) {
            uint32_t expected = 0xff000000u | (x << 16) | (y << 8) | (x ^ y);
            if (output[y][x] != expected) {
                fprintf(stderr, "WAYLAND pixel %u,%u got %08x expected %08x\n",
                        x, y, output[y][x], expected);
                _exit(1);
            }
        }
    }
    wl_buffer_send_release(pending);
    wl_callback_send_done(frame, FRAME_MS);
    wl_resource_destroy(frame);
    presented = true;
}

static void destroy_surface(struct wl_client *c, struct wl_resource *s)
{
    (void)c;
    wl_resource_destroy(s);
}

static const struct wl_surface_interface surface_ops = {
    .destroy = destroy_surface, .attach = attach, .damage = damage,
    .frame = request_frame, .commit = commit,
};

static void create_surface(struct wl_client *c, struct wl_resource *r, uint32_t id)
{
    (void)r;
    CHECK(!surface);
    surface = wl_resource_create(c, &wl_surface_interface, 1, id);
    CHECK(surface);
    wl_resource_set_implementation(surface, &surface_ops, NULL, NULL);
}

static void bind_compositor(struct wl_client *c, void *data, uint32_t v, uint32_t id)
{
    (void)data;
    static const struct wl_compositor_interface ops = {.create_surface = create_surface};
    CHECK(v == 1);
    struct wl_resource *r = wl_resource_create(c, &wl_compositor_interface, 1, id);
    CHECK(r);
    wl_resource_set_implementation(r, &ops, NULL, NULL);
}

/* Client: the memfd is created after fork, never inherited by the server. */
static struct wl_compositor *compositor;
static struct wl_shm *shm;
static bool released, done;

static void global(void *data, struct wl_registry *r, uint32_t id,
                   const char *name, uint32_t version)
{
    (void)data;
    CHECK(version >= 1);
    if (!strcmp(name, "wl_compositor"))
        compositor = wl_registry_bind(r, id, &wl_compositor_interface, 1);
    if (!strcmp(name, "wl_shm"))
        shm = wl_registry_bind(r, id, &wl_shm_interface, 1);
}

static void release(void *data, struct wl_buffer *b)
{
    CHECK(data == b && !released);
    released = true;
}

static void complete(void *data, struct wl_callback *cb, uint32_t ms)
{
    CHECK(data == cb && !done && ms == FRAME_MS);
    done = true;
}

static void client(int fd)
{
    role = "client";
    alarm(10);
    static const struct wl_registry_listener globals = {.global = global};
    static const struct wl_callback_listener frames = {.done = complete};
    static const struct wl_buffer_listener buffers = {.release = release};
    struct wl_display *d = wl_display_connect_to_fd(fd);
    CHECK(d);
    struct wl_registry *r = wl_display_get_registry(d);
    CHECK(r && !wl_registry_add_listener(r, &globals, NULL));
    SYS(wl_display_roundtrip(d));
    CHECK(compositor && shm);

    int mem = memfd_create("guest-frame", MFD_CLOEXEC);
    SYS(mem);
    SYS(ftruncate(mem, SIZE));
    uint32_t *pixels = mmap(NULL, SIZE, PROT_READ | PROT_WRITE, MAP_SHARED, mem, 0);
    if (pixels == MAP_FAILED) fail("mmap", errno);
    struct wl_shm_pool *pool = wl_shm_create_pool(shm, mem, SIZE);
    CHECK(pool);
    SYS(close(mem));
    struct wl_buffer *b = wl_shm_pool_create_buffer(pool, 0, WIDTH, HEIGHT, STRIDE,
                                                     WL_SHM_FORMAT_ARGB8888);
    CHECK(b && !wl_buffer_add_listener(b, &buffers, b));
    wl_shm_pool_destroy(pool);
    SYS(wl_display_roundtrip(d)); /* Server has mapped the pool before painting. */
    for (unsigned i = 0; i < WIDTH * HEIGHT; ++i) {
        unsigned x = i % WIDTH, y = i / WIDTH;
        pixels[i] = 0xff000000u + 65536 * x + 256 * y + (x ^ y);
    }
    struct wl_surface *s = wl_compositor_create_surface(compositor);
    CHECK(s);
    wl_surface_attach(s, b, 0, 0);
    wl_surface_damage(s, 0, 0, WIDTH, HEIGHT);
    struct wl_callback *cb = wl_surface_frame(s);
    CHECK(cb && !wl_callback_add_listener(cb, &frames, cb));
    wl_surface_commit(s);
    while (!done || !released) SYS(wl_display_dispatch(d));
    wl_callback_destroy(cb);
    wl_surface_destroy(s);
    wl_buffer_destroy(b);
    SYS(munmap(pixels, SIZE));
    wl_shm_destroy(shm);
    wl_compositor_destroy(compositor);
    wl_registry_destroy(r);
    wl_display_disconnect(d);
}

int main(void)
{
    CHECK(signal(SIGALRM, timeout) != SIG_ERR);
    alarm(15);
    int pair[2];
    SYS(socketpair(AF_UNIX, SOCK_STREAM, 0, pair));
    pid_t pid = fork();
    SYS(pid);
    if (!pid) {
        SYS(close(pair[0]));
        client(pair[1]);
        return 0;
    }
    SYS(close(pair[1]));
    struct wl_display *d = wl_display_create();
    CHECK(d);
    SYS(wl_display_init_shm(d));
    CHECK(wl_global_create(d, &wl_compositor_interface, 1, NULL, bind_compositor));
    CHECK(wl_client_create(d, pair[0]));
    struct wl_event_loop *loop = wl_display_get_event_loop(d);
    int status;
    for (unsigned i = 0; !presented; ++i) {
        CHECK(i < 128);
        SYS(wl_event_loop_dispatch(loop, 100));
        wl_display_flush_clients(d);
        if (!presented) {
            pid_t result = waitpid(pid, &status, WNOHANG);
            SYS(result);
            if (result) fail("client exited before presentation", 0);
        }
    }
    SYS(waitpid(pid, &status, 0));
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    wl_display_destroy_clients(d);
    wl_display_destroy(d);
    alarm(0);
    puts("WAYLAND registry compositor shm memfd scm_rights pixman 64x32 pixels=2048 release frame=1234 ok");
    return 0;
}
