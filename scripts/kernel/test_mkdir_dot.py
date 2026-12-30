"""Compare Linux mkdir/mkdirat dot walks and rejected edits with both guests."""
import errno
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { \
    if (!(x)) { printf("line %d: %s errno %d\n", __LINE__, #x, errno); return 1; } \
} while (0)
#define MK(path) syscall(SYS_mkdir, path, 0755)
#define AT(fd, path) syscall(SYS_mkdirat, fd, path, 0755)
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))

/* Every operation reported here returns exactly zero or -1. Keep going after
   an errno mismatch so that one run diagnoses all affected walks. */
static int code(long rc) { return rc == -1 ? errno : rc == 0 ? 0 : -1; }
#define CASE(call, want) do { \
    int got = code(call); \
    printf("%s=%d\n", #call, got); \
    bad |= got != (want); \
} while (0)

static int directory(int fd, const char *path) {
    struct stat st;
    if (fstatat(fd, path, &st, 0)) return -1;
    if (S_ISDIR(st.st_mode)) return 0;
    errno = ENOTDIR;
    return -1;
}

/* mkdir -p jump/../new/./leaf: only tolerate an existing directory. */
static int parents(int fd) {
    const char *part[] = {"jump", "jump/..", "jump/../new", "jump/../new/.", "jump/../new/./leaf"};
    for (size_t i = 0; i < COUNT(part); ++i) {
        if (AT(fd, part[i]) == 0) continue;
        if (errno != EEXIST || directory(fd, part[i])) return -1;
    }
    return 0;
}

int main(void) {
    int bad = 0;
    umask(0);
    CHECK(!mkdir("tree", 0700) && !mkdir("tree/cwd", 0700) && !chdir("tree/cwd"));
    CHECK(!mkdir("base", 0700));
    int d = open("base", O_RDONLY | O_DIRECTORY);
    CHECK(d >= 0 && !mkdirat(d, "real", 0700) && !mkdirat(d, "real/deep", 0700));
    CHECK(!mkdirat(d, "empty", 0700) && !mkdirat(d, "spare", 0700));
    CHECK(!symlinkat("real/deep", d, "jump"));
    CHECK(!symlinkat("missing", d, "dangling") && !symlinkat("cycle", d, "cycle"));
    int f = openat(d, "file", O_CREAT | O_EXCL | O_RDWR, 0600);
    CHECK(f >= 0 && write(f, "x", 1) == 1);
    const char *watch[] = {"..", ".", "base", "base/empty", "base/spare", "base/real",
                           "base/real/deep", "base/jump", "base/file", "base/dangling", "base/cycle"};
    struct stat before[COUNT(watch)], st;
    for (size_t i = 0; i < COUNT(watch); ++i) CHECK(!lstat(watch[i], &before[i]));

    CASE(MK("."), EEXIST);
    CASE(MK(".."), EEXIST);
    CASE(MK("base//.///"), EEXIST);
    CASE(MK("base/real/../"), EEXIST);
    CASE(MK("base/jump/.."), EEXIST);
    CASE(AT(AT_FDCWD, "./."), EEXIST);
    CASE(AT(d, "."), EEXIST);
    CASE(AT(d, ".."), EEXIST);
    CASE(AT(d, "real/./deep//.//"), EEXIST);
    CASE(AT(d, "jump//..///"), EEXIST);
    CASE(MK("base/missing/."), ENOENT);
    CASE(AT(d, "missing/.."), ENOENT);
    CASE(MK("base/file/.."), ENOTDIR);
    CASE(AT(d, "file/."), ENOTDIR);
    CASE(AT(d, "missing/../wrong"), ENOENT);
    CASE(MK("base/file/../wrong"), ENOTDIR);
    CASE(AT(f, ".."), ENOTDIR);
    CASE(AT(-1, "."), EBADF);
    CASE(AT(d, ""), ENOENT);
    CASE(rmdir("base/empty/."), EINVAL);

    /* These errors differ independently of mkdir's terminal-dot guard. */
    int src = code(rename("base/empty/.", "base/moved"));
    int dst = code(renameat(d, "spare", d, "empty/./"));
    int up_src = code(renameat(d, "jump/..", d, "moved"));
    int up_dst = code(renameat(d, "spare", d, "jump/.."));
    int remove_up = code(unlinkat(d, "jump/..", AT_REMOVEDIR));
    int remove_dot = code(unlinkat(d, "empty/.", 0));
    CASE(MK("base/file/"), EEXIST);
    CASE(AT(d, "jump/"), EEXIST);
    CASE(AT(d, "dangling///"), EEXIST);
    CASE(MK("base/cycle/"), EEXIST);
    CASE(AT(d, "dangling/child/"), ENOENT);
    CASE(AT(d, "cycle/child/"), ELOOP);
    CASE(AT(d, "file/child/"), ENOTDIR);
    CASE(AT(d, "file//"), EEXIST);
    CASE(AT(d, "real//"), EEXIST);

    for (size_t i = 0; i < COUNT(watch); ++i) {
        CHECK(!lstat(watch[i], &st));
        CHECK(st.st_ino == before[i].st_ino && st.st_mode == before[i].st_mode);
        CHECK(st.st_nlink == before[i].st_nlink && st.st_size == before[i].st_size);
    }
    char c;
    CHECK(pread(f, &c, 1, 0) == 1 && c == 'x');
    CASE(fstatat(d, "moved", &st, AT_SYMLINK_NOFOLLOW), ENOENT);
    CASE(fstatat(d, "missing", &st, AT_SYMLINK_NOFOLLOW), ENOENT);
    CASE(fstatat(d, "wrong", &st, AT_SYMLINK_NOFOLLOW), ENOENT);

    CASE(AT(d, "../peer"), 0);
    CASE(directory(AT_FDCWD, "peer"), 0);
    CASE(fstatat(d, "peer", &st, AT_SYMLINK_NOFOLLOW), ENOENT);
    CASE(MK("base/./real/../...///"), 0);
    CASE(AT(d, "..."), EEXIST);
    CASE(directory(d, "..."), 0);
    CASE(AT(d, "jump/../made/"), 0);
    CASE(directory(d, "real/made"), 0);
    CASE(fstatat(d, "made", &st, AT_SYMLINK_NOFOLLOW), ENOENT);
    CASE(parents(d), 0);
    CASE(directory(d, "real/new/leaf"), 0);
    CASE(fstatat(d, "new", &st, AT_SYMLINK_NOFOLLOW), ENOENT);
    CHECK(!close(f) && !close(d));
    printf("edit=%d,%d,%d,%d,%d,%d\n", src, dst, up_src, up_dst, remove_up, remove_dot);
    return bad;
}
'''

# Existing differences: Form rejects every terminal dot edit with EINVAL,
# unlike Linux. Pin those edit errors separately. Every mkdir and mkdirat
# errno and postcondition above must now match Linux, including final links.
LAYOUT = b'edit=%d,%d,%d,%d,%d,%d\n'
LINUX_CONTROLS = LAYOUT % ((errno.EBUSY,) * 4 + (errno.ENOTEMPTY, errno.EISDIR))
FORM_CONTROLS = LAYOUT % ((errno.EINVAL,) * 6)


class MkdirDot(unittest.TestCase):
    maxDiff = None

    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        cwd = Path(tmp.name).resolve()
        binary = cwd / 'mkdir-dot'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=cwd, check=True, timeout=30)
        run = subprocess.run([binary], cwd=cwd, capture_output=True, timeout=10)
        self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
        self.assertTrue(run.stdout.endswith(LINUX_CONTROLS), run.stdout)
        return binary, run.stdout.removesuffix(LINUX_CONTROLS)

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        expected = b'Form Kernel: x86_64\n' + native + FORM_CONTROLS + b'\nForm Kernel: exit 0x0 \n'
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/mkdir-dot', binary, '--', '/mkdir-dot'],
                                     cwd=binary.parent, stdin=subprocess.DEVNULL,
                                     capture_output=True, timeout=45)
                self.assertEqual(run.stdout.decode('ascii'), expected.decode('ascii'), run.stderr)
                self.assertEqual((run.returncode, run.stderr), (0, b''))


if __name__ == '__main__':
    unittest.main()
