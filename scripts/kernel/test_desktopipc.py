"""Local PNG thumbnail handoff. Requires cc, glibc and libpng16 development files."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
EXPECTED = b'POSIX shm SCM_RIGHTS PNG 2x2 RGBA -> BGRA 563412ff89674580ccbbddff03020140\n'
PROBE = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <png.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); _exit(1); } } while (0)
struct frame {
    png_alloc_size_t size;
    unsigned char png[2048], out[16];
    unsigned ready;
};
static struct frame *map_frame(int fd) {
    struct frame *f = mmap(NULL, sizeof *f, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    CHECK(f != MAP_FAILED);
    return f;
}
static int transfer(int sock, int fd) {
    union { struct cmsghdr align; char bytes[CMSG_SPACE(sizeof(int))]; } control = {0};
    char tag = fd < 0 ? 0 : 'P';
    struct iovec data = {&tag, 1};
    struct msghdr msg = {.msg_iov=&data, .msg_iovlen=1,
                         .msg_control=control.bytes, .msg_controllen=sizeof control.bytes};
    if (fd >= 0) {
        struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
        c->cmsg_level = SOL_SOCKET;
        c->cmsg_type = SCM_RIGHTS;
        c->cmsg_len = CMSG_LEN(sizeof fd);
        memcpy(CMSG_DATA(c), &fd, sizeof fd);
        CHECK(sendmsg(sock, &msg, 0) == 1);
    } else {
        CHECK(recvmsg(sock, &msg, 0) == 1 && tag == 'P' && !(msg.msg_flags & MSG_CTRUNC));
        struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
        CHECK(c && c->cmsg_level == SOL_SOCKET && c->cmsg_type == SCM_RIGHTS);
        CHECK(c->cmsg_len == CMSG_LEN(sizeof fd));
        memcpy(&fd, CMSG_DATA(c), sizeof fd);
        CHECK(fd >= 0);
    }
    return fd;
}
int main(void) {
    int pair[2], status;
    CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, pair));
    pid_t child = fork();
    CHECK(child >= 0);
    // Create only after fork so the decoder cannot inherit the fd or mapping.
    if (!child) {
        CHECK(!close(pair[0]));
        int fd = transfer(pair[1], -1);
        struct frame *f = map_frame(fd);
        CHECK(!close(fd));
        CHECK(__atomic_load_n(&f->ready, __ATOMIC_ACQUIRE) == 1);
        CHECK(f->size && f->size <= sizeof f->png);
        png_image im = {.version=PNG_IMAGE_VERSION};
        CHECK(png_image_begin_read_from_memory(&im, f->png, f->size));
        CHECK(im.width == 2 && im.height == 2);
        im.format = PNG_FORMAT_BGRA;
        CHECK(png_image_finish_read(&im, NULL, f->out, 0, NULL));
        png_image_free(&im);
        __atomic_store_n(&f->ready, 2, __ATOMIC_RELEASE);
        CHECK(!munmap(f, sizeof *f));
        _exit(0);
    }
    CHECK(!close(pair[1]));
    char name[64];
    snprintf(name, sizeof name, "/thumbnail-%d", getpid());
    int fd = shm_open(name, O_CREAT | O_EXCL | O_RDWR, 0600);
    CHECK(fd >= 0);
    CHECK(!shm_unlink(name));
    CHECK(!ftruncate(fd, sizeof(struct frame)));
    struct frame *f = map_frame(fd);
    const unsigned char rgba[] = {0x12,0x34,0x56,255, 0x45,0x67,0x89,128,
                                  0xdd,0xbb,0xcc,255, 1,2,3,64};
    png_image im = {.version=PNG_IMAGE_VERSION, .width=2, .height=2, .format=PNG_FORMAT_RGBA};
    f->size = sizeof f->png;
    CHECK(png_image_write_to_memory(&im, f->png, &f->size, 0, rgba, 0, NULL));
    png_image_free(&im);
    __atomic_store_n(&f->ready, 1, __ATOMIC_RELEASE);
    transfer(pair[0], fd);
    CHECK(!close(fd));
    CHECK(waitpid(child, &status, 0) == child && WIFEXITED(status) && !WEXITSTATUS(status));
    CHECK(__atomic_load_n(&f->ready, __ATOMIC_ACQUIRE) == 2);
    const unsigned char expected[] = {0x56,0x34,0x12,255, 0x89,0x67,0x45,128,
                                      0xcc,0xbb,0xdd,255, 3,2,1,64};
    CHECK(!memcmp(f->out, expected, 16));
    printf("POSIX shm SCM_RIGHTS PNG 2x2 RGBA -> BGRA ");
    for (unsigned i = 0; i < 16; ++i) printf("%02x", f->out[i]);
    putchar('\n');
    CHECK(!munmap(f, sizeof *f));
}
'''


class DesktopIPC(unittest.TestCase):
    def build(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.binary = self.cwd / 'desktopipc'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', self.binary,
                        '-lpng16'], cwd=self.cwd,
                       input=source.encode(), check=True, timeout=30)

    def native(self):
        return subprocess.run([self.binary], cwd=self.cwd, env={},
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=10)

    def test_native(self):
        self.build()
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (0, EXPECTED), result.stderr)

    def test_wrong_pixel(self):
        self.build(PROBE.replace('im.format = PNG_FORMAT_BGRA;', 'im.format = PNG_FORMAT_RGBA;'))
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (1, b''), result.stderr)
        self.assertIn(b'failed: !memcmp(f->out, expected, 16)', result.stderr)

    def test_linux_abi(self):
        import test_machine
        self.build()
        native = self.native()
        self.assertEqual((native.returncode, native.stdout), (0, EXPECTED), native.stderr)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                self.args = [KERNEL, backend, '--report', '--memory', '256']
                test_machine.FormApplications.elf(self, '/desktopipc', self.binary)
                result = subprocess.run([*self.args, '--', '/desktopipc'], cwd=self.cwd,
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native.stdout +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
