"""Headless Wayland roundtrip and bidirectional shared pixel visibility."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
EXPECTED = b'wl_shm@1 wl_buffer@1 ARGB8888 2x1 ff123456 -> ffabcdef release\n'
PROBE = r'''
#define _GNU_SOURCE
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#include <wayland-client.h>
#include <wayland-server.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); _exit(1); } } while (0)
static struct wl_shm *shm;
static int released, processed, disconnected;
static void global(void *data, struct wl_registry *reg, uint32_t id,
                   const char *name, uint32_t version) {
    if (!strcmp(name, "wl_shm") && version >= 1)
        shm = wl_registry_bind(reg, id, &wl_shm_interface, 1);
}
static void removed(void *data, struct wl_registry *reg, uint32_t id) { CHECK(0); }
static void release(void *data, struct wl_buffer *buffer) { released++; }
static const struct wl_registry_listener registry_events = {global, removed};
static const struct wl_buffer_listener buffer_events = {release};

static void client(int socket) {
    struct wl_display *d = wl_display_connect_to_fd(socket);
    CHECK(d);
    struct wl_registry *reg = wl_display_get_registry(d);
    CHECK(reg && !wl_registry_add_listener(reg, &registry_events, NULL));
    CHECK(wl_display_roundtrip(d) >= 0 && shm && wl_shm_get_version(shm) == 1);
    // Created after fork: neither descriptor nor mapping can be inherited.
    int fd = memfd_create("pixels", MFD_CLOEXEC);
    CHECK(fd >= 0 && !ftruncate(fd, 4096));
    volatile uint32_t *pixels = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    CHECK(pixels != MAP_FAILED);
    pixels[0] = 0x1234;
    pixels[1] = 0xff123456;
    pixels[2] = 0xff654321;
    struct wl_shm_pool *pool = wl_shm_create_pool(shm, fd, 4096);
    CHECK(pool && !close(fd));
    struct wl_buffer *b = wl_shm_pool_create_buffer(pool, 4, 2, 1, 8, WL_SHM_FORMAT_ARGB8888);
    CHECK(b && wl_buffer_get_version(b) == 1 && !wl_buffer_add_listener(b, &buffer_events, NULL));
    wl_shm_pool_destroy(pool);
    CHECK(wl_display_flush(d) >= 0);
    while (!released) CHECK(wl_display_dispatch(d) >= 0);
    CHECK(released == 1 && pixels[0] == 0x1234 && pixels[2] == 0xff654321);
    CHECK(pixels[1] == 0xffabcdef);
    printf("wl_shm@%u wl_buffer@%u ARGB8888 2x1 ff123456 -> %08x release\n",
           wl_shm_get_version(shm), wl_buffer_get_version(b), pixels[1]);
    CHECK(!fflush(stdout));
    wl_buffer_destroy(b);
    wl_shm_destroy(shm);
    wl_registry_destroy(reg);
    wl_display_disconnect(d);
    CHECK(!munmap((void *)pixels, 4096));
}

static void gone(struct wl_listener *listener, void *data) { disconnected = 1; }
static enum wl_iterator_result inspect(struct wl_resource *r, void *data) {
    struct wl_shm_buffer *b = wl_shm_buffer_get(r);
    if (!b) return WL_ITERATOR_CONTINUE;
    CHECK(wl_resource_get_version(r) == 1 && wl_shm_buffer_get_width(b) == 2 &&
          wl_shm_buffer_get_height(b) == 1 && wl_shm_buffer_get_stride(b) == 8 &&
          wl_shm_buffer_get_format(b) == WL_SHM_FORMAT_ARGB8888);
    wl_shm_buffer_begin_access(b);
    volatile uint32_t *p = wl_shm_buffer_get_data(b);
    CHECK(p[0] == 0xff123456 && p[1] == 0xff654321);
    p[0] = 0xffabcdef;
    wl_shm_buffer_end_access(b);
    wl_buffer_send_release(r);
    processed = 1;
    return WL_ITERATOR_STOP;
}
int main(void) {
    int pair[2], status;
    CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, pair));
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        CHECK(!close(pair[0]));
        client(pair[1]);
        _exit(0);
    }
    CHECK(!close(pair[1]));
    struct wl_display *d = wl_display_create();
    CHECK(d && !wl_display_init_shm(d));
    struct wl_client *c = wl_client_create(d, pair[0]);
    CHECK(c);
    struct wl_listener listener = {.notify = gone};
    wl_client_add_destroy_listener(c, &listener);
    while (!processed) {
        CHECK(!wl_event_loop_dispatch(wl_display_get_event_loop(d), 3000));
        CHECK(!disconnected);
        wl_client_for_each_resource(c, inspect, NULL);
        wl_display_flush_clients(d);
    }
    CHECK(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status));
    wl_display_destroy_clients(d);
    wl_display_destroy(d);
}
'''


class Wayland(unittest.TestCase):
    def build(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.binary = self.cwd / 'wayland'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', self.binary,
                        '-lwayland-client', '-lwayland-server'], cwd=self.cwd,
                       input=source.encode(), check=True, timeout=30)

    def native(self):
        return subprocess.run([self.binary], cwd=self.cwd, env={'XDG_RUNTIME_DIR': str(self.cwd)},
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=10)

    def test_native(self):
        self.build()
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (0, EXPECTED), result.stderr)

    def test_wrong_pixel(self):
        self.build(PROBE.replace('p[0] = 0xffabcdef;', 'p[0] = 0xffabcdef - 1;'))
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (1, b''), result.stderr)
        self.assertIn(b'failed: pixels[1] == 0xffabcdef', result.stderr)

    def test_linux_abi(self):
        import test_machine
        self.build()
        native = self.native()
        self.assertEqual((native.returncode, native.stdout), (0, EXPECTED), native.stderr)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                self.args = [KERNEL, backend, '--report', '--memory', '256']
                test_machine.FormApplications.elf(self, '/wayland', self.binary)
                result = subprocess.run([*self.args, '--', '/wayland'], cwd=self.cwd,
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native.stdout +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
