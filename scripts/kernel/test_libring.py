"""Requires cc, shared liburing 2.x and headers, enabled Linux io_uring and
writable regular storage with fsync. Linux only: python3 test_libring.py LibRing.test_native
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
EXPECTED = b'probe ok, 12 nops, write 6, sync 0, reads cdef ab cdef EOF\n'
CLIENT = r'''
#include <liburing.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); return __LINE__; } } while (0)
static struct io_uring ring;
static unsigned long long tag = 0xfedcba9800000000ULL;

// NOPs may complete in any order. Serialize dependent file operations.
static int complete(unsigned count, int result) {
    int n = io_uring_submit_and_wait(&ring, count);
    CHECK(n == (int)count);
    unsigned seen = 0;
    for (unsigned i = 0; i < count; ++i) {
        struct io_uring_cqe *c;
        CHECK(!io_uring_wait_cqe(&ring, &c));
        CHECK(c->res == result && !c->flags);
        unsigned long long index = c->user_data - tag;
        CHECK(index < count && !(seen & (1u << index)));
        seen |= 1u << index;
        io_uring_cqe_seen(&ring, c);
    }
    CHECK(!io_uring_cq_ready(&ring));
    tag += count;
    return 0;
}

int main(void) {
    struct io_uring_params p = {0};
    int rc = io_uring_queue_init_params(4, &ring, &p);
    if (rc) fprintf(stderr, "queue init: %d\n", rc);
    CHECK(!rc && (p.features & IORING_FEAT_RW_CUR_POS));
    struct io_uring_probe *probe = io_uring_get_probe_ring(&ring);
    CHECK(probe && io_uring_opcode_supported(probe, IORING_OP_NOP)
          && io_uring_opcode_supported(probe, IORING_OP_WRITE)
          && io_uring_opcode_supported(probe, IORING_OP_READ)
          && io_uring_opcode_supported(probe, IORING_OP_FSYNC));
    io_uring_free_probe(probe);
    struct io_uring_sqe *s;
    for (int batch = 0; batch < 3; ++batch) {
        for (unsigned i = 0; i < 4; ++i) {
            s = io_uring_get_sqe(&ring);
            CHECK(s);
            io_uring_prep_nop(s);
            s->user_data = tag + i;
        }
        CHECK(!complete(4, 0));
    }
    int fd = open("sample", O_CREAT | O_EXCL | O_RDWR, 0600);
    CHECK(fd >= 0);
    s = io_uring_get_sqe(&ring);
    CHECK(s);
    io_uring_prep_write(s, fd, "abcdef", 6, 0);
    s->user_data = tag;
    CHECK(!complete(1, 6));
    s = io_uring_get_sqe(&ring);
    CHECK(s);
    io_uring_prep_fsync(s, fd, 0);
    s->user_data = tag;
    CHECK(!complete(1, 0));
    const char *want[] = {"cdef", "ab", "cdef", ""};
    int pos[] = {0, 2, 6, 6};
    for (int i = 0; i < 4; ++i) {
        char buf[9];
        memset(buf, '#', sizeof buf);
        s = io_uring_get_sqe(&ring);
        CHECK(s);
        io_uring_prep_read(s, fd, buf, i == 1 ? 2 : 8, i ? -1 : 2);
        s->user_data = tag;
        size_t len = strlen(want[i]);
        CHECK(!complete(1, len));
        CHECK(!memcmp(buf, want[i], len));
        for (size_t j = len; j < sizeof buf; ++j) CHECK(buf[j] == '#');
        CHECK(lseek(fd, 0, SEEK_CUR) == pos[i]);
    }
    CHECK(!close(fd));
    io_uring_queue_exit(&ring);
    puts("probe ok, 12 nops, write 6, sync 0, reads cdef ab cdef EOF");
}
'''


class LibRing(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()

    def compile_client(self, source):
        exe = self.root / 'client'
        subprocess.run(['cc', '-O2', '-Wall', '-x', 'c', '-', '-luring', '-o', exe],
                       input=source.encode(), check=True, timeout=30)
        return exe

    def linux(self, exe, name):
        cwd = self.root / name
        cwd.mkdir()
        return subprocess.run([exe], cwd=cwd, capture_output=True, timeout=30)

    def test_native(self):
        exe = self.compile_client(CLIENT)
        for i in range(5):
            run = self.linux(exe, str(i))
            self.assertEqual((run.returncode, run.stdout), (0, EXPECTED), run.stderr)
        wrong = CLIENT.replace('"abcdef"', '"abcdeX"')
        run = self.linux(self.compile_client(wrong), 'wrong')
        self.assertGreater(run.returncode, 0)
        self.assertIn(b'failed: !memcmp', run.stderr)

    def test_guest(self):
        exe = self.compile_client(CLIENT)
        native = self.linux(exe, 'linux')
        self.assertEqual((native.returncode, native.stdout), (0, EXPECTED), native.stderr)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/client', exe, '--', '/client'],
                                     cwd=self.root, stdin=subprocess.DEVNULL,
                                     capture_output=True, timeout=45)
                self.assertEqual((run.returncode, run.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native.stdout +
                                  b'\nForm Kernel: exit 0x0 \n'), (run.stdout, run.stderr))


if __name__ == '__main__':
    unittest.main()
