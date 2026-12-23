"""Guest-only UNIX pathname streams, Linux differential and proof controls."""
import subprocess
import unittest

import test_unixnames as names

PROBE = names.PROBE.split('int main(void)')[0] + r'''
#include <sys/stat.h>
static struct sockaddr_un address(const char *path) {
    struct sockaddr_un a = {.sun_family = AF_UNIX};
    strcpy(a.sun_path, path);
    return a;
}
int main(int argc, char **argv) {
    /* A private native cwd, the isolated guest root in the kernel. */
    int guest = argc > 1;
    umask(0077);
    CHECK(mkdir("run", 0700) == 0);
    CHECK(mkdir("run/user", 0700) == 0);
    CHECK(mkdir("run/user/1000", 0700) == 0);
    struct sockaddr_un a = address(guest ? "/run/user/1000/wayland-0" : "run/user/1000/wayland-0");
    struct sockaddr_un b = address("run/user/1000/moved");
    struct sockaddr_un alt = address("run//user/./1000/wayland-0");
    struct sockaddr_un image = address("paths");
    int len = 3 + strlen(a.sun_path);
    int l = endpoint(), c = endpoint(), d = endpoint();
    CHECK(l >= 0 && c >= 0 && d >= 0);
    ERROR(bind(l, SA(&image), sizeof image), EADDRINUSE);
    ERROR(connect(c, SA(&a), sizeof a), ENOENT);
    int f = open(a.sun_path, O_CREAT | O_EXCL | O_WRONLY, 0600);
    CHECK(f >= 0 && close(f) == 0);
    ERROR(bind(l, SA(&a), sizeof a), EADDRINUSE);
    ERROR(connect(c, SA(&a), sizeof a), ECONNREFUSED);
    CHECK(unlink(a.sun_path) == 0);
    if (geteuid() != 0) {
        CHECK(chmod("run/user/1000", 0500) == 0);
        ERROR(bind(l, SA(&a), sizeof a), EACCES);
        CHECK(chmod("run/user/1000", 0700) == 0);
    }
    /* Omitted terminator must not consume the byte past the supplied extent. */
    a.sun_path[len - 3] = 'x';
    CHECK(bind(l, SA(&a), len - 1) == 0);
    a.sun_path[len - 3] = 0;
    CHECK(name_is(l, 0, &a, len, 111));
    struct stat st;
    CHECK(stat(a.sun_path, &st) == 0 && S_ISSOCK(st.st_mode) && (st.st_mode & 0777) == 0700);
    ino_t old = st.st_ino;
    ERROR(bind(d, SA(&alt), sizeof alt), EADDRINUSE);
    ERROR(connect(c, SA(&a), sizeof a), ECONNREFUSED);
    CHECK(listen(l, 4) == 0);
    struct ucred who;
    socklen_t credlen = sizeof who;
    CHECK(getsockopt(l, SOL_SOCKET, SO_PEERCRED, &who, &credlen) == 0);
    CHECK(credlen == sizeof who && who.pid == getpid() && who.uid == geteuid() && who.gid == getegid());
    if (geteuid() != 0) {
        CHECK(chmod(a.sun_path, 0400) == 0);
        ERROR(connect(c, SA(&a), sizeof a), EACCES);
        CHECK(chmod(a.sun_path, 0600) == 0);
        CHECK(chmod("run/user", 0600) == 0);
        ERROR(connect(c, SA(&a), sizeof a), EACCES);
        CHECK(chmod("run/user", 0700) == 0);
    }
    CHECK(connect(c, SA(&alt), sizeof alt) == 0);
    int p = accept(l, NULL, NULL);
    CHECK(p >= 0 && name_is(c, 1, &a, len, 111));
    CHECK(rename(a.sun_path, b.sun_path) == 0);
    CHECK(stat(b.sun_path, &st) == 0 && st.st_ino == old);
    int e = endpoint();
    CHECK(e >= 0);
    ERROR(connect(e, SA(&a), sizeof a), ENOENT);
    CHECK(connect(e, SA(&b), sizeof b) == 0 && name_is(e, 1, &a, len, 111));
    int q = accept(l, NULL, NULL);
    CHECK(q >= 0 && name_is(q, 0, &a, len, 111));
    CHECK(unlink(b.sun_path) == 0);
    CHECK(bind(d, SA(&a), sizeof a) == 0 && listen(d, 1) == 0);
    CHECK(stat(a.sun_path, &st) == 0 && st.st_ino != old);
    int h = endpoint();
    CHECK(h >= 0 && connect(h, SA(&a), sizeof a) == 0);
    ERROR(accept(l, NULL, NULL), EAGAIN);
    CHECK(accept(d, NULL, NULL) >= 0);
    char byte;
    CHECK(write(c, "x", 1) == 1 && read(p, &byte, 1) == 1 && byte == 'x');
    CHECK(close(d) == 0);
    int stale = endpoint();
    CHECK(stale >= 0);
    ERROR(connect(stale, SA(&a), sizeof a), ECONNREFUSED);
    ERROR(bind(stale, SA(&a), sizeof a), EADDRINUSE);
    CHECK(unlink(a.sun_path) == 0);
    /* 108 non-NUL bytes acquire a terminator beyond sockaddr_un. */
    unsigned char full[111];
    memset(a.sun_path, 'w', sizeof a.sun_path);
    memcpy(full, &a, sizeof a);
    full[110] = 0;
    CHECK(bind(stale, SA(&a), sizeof a) == 0 && name_is(stale, 0, full, 111, 111));
    CHECK(listen(stale, 1) == 0);
    int last = endpoint();
    CHECK(last >= 0 && connect(last, SA(&a), sizeof a) == 0 && name_is(last, 1, full, 111, 110));
    CHECK(unlink((char *)full + 2) == 0);
    /* Full abstract names retain the last byte and embedded NULs. */
    a.sun_path[0] = 0;
    int pid = getpid();
    memcpy(a.sun_path + 1, &pid, sizeof pid);
    int absfd = endpoint(), other = endpoint();
    CHECK(absfd >= 0 && other >= 0 && bind(absfd, SA(&a), sizeof a) == 0);
    CHECK(name_is(absfd, 0, &a, 110, 111));
    a.sun_path[107]++;
    CHECK(bind(other, SA(&a), sizeof a) == 0);
    if (guest) {
        /* Unsupported guest operations must not create a persistent socket. */
        CHECK(mkdir("/persist", 0700) == 0 || errno == EEXIST);
        struct sockaddr_un volume = address("/persist/blocked");
        int blocked = endpoint();
        CHECK(blocked >= 0);
        ERROR(bind(blocked, SA(&volume), sizeof volume), EOPNOTSUPP);
        ERROR(stat(volume.sun_path, &st), ENOENT);
    }
    puts("unix paths ok");
    return 0;
}
'''


class UnixPaths(unittest.TestCase):
    scratch = names.UnixNames.scratch
    check_mutations = names.UnixNames.check_mutations

    def native(self):
        root = self.scratch()
        binary = root / 'paths'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       check=True, timeout=30)
        result = subprocess.run([binary], cwd=root, capture_output=True, timeout=30)
        self.assertEqual((result.returncode, result.stdout), (0, b'unix paths ok\n'), result.stderr)
        return root, binary, result.stdout

    def test_linux_abi(self):
        root, binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([names.KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/paths', binary, '--', '/paths', 'guest'],
                                        cwd=root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_paths(self):
        self.check_mutations((
            ('unixPath', 'call kCopy raw buf n', 'call kCopy raw buf 110',
             'dokCopy unixRaw buf n (fun (ignored2', 'dokCopy unixRaw buf (lit 0x6e) (fun (ignored2', 'UnixRawChecked'),
            ('unixPath', 'q = raw + n', 'q = raw + 110',
             'write8 (plus unixRaw n) (lit LoopWord0) (lit LoopWord0)\n      (read8',
             'write8 (plus unixRaw (lit 0x6e)) (lit LoopWord0) (lit LoopWord0)\n      (read8', 'UnixRawChecked'),
            ('unixSnapshot', 'store64 s b 264', 'store64 s a 264',
             'write64 s (lit 0x108) listenerPid', 'write64 s (lit 0x108) clientPid', 'UnixPeersChecked'),
            ('unixSnapshot', 'store64 p a 264', 'store64 p b 264',
             'write64 p (lit 0x108) clientPid', 'write64 p (lit 0x108) listenerPid', 'UnixPeersChecked'),
            ('unixSnapshot', 'call kCopy z a x', 'call kCopy z a y',
             '(plus s (lit 0x110)) clientLength', '(plus s (lit 0x110)) serverLength', 'UnixPeersChecked'),
            ('unixReach_scan', 'if owner != node goto skip', 'if owner != owner goto skip',
             'eq owner6 node', 'eq owner6 owner6', 'UnixReachChecked'),
            ('unixReach_scan', 'owner = load64 p 192', 'owner = load64 p 248',
             'read64 p (lit 0xc0) (fun (owner6', 'read64 p (lit 0xf8) (fun (owner6', 'UnixReachChecked'),
            ('unixLeaf', 'if node != 0 goto conflict', 'if node != node goto conflict',
             'eq node0 (lit LoopWord0)', 'eq node0 node0', 'UnixBindChecked'),
            ('unixLeaf', 'v = call nsInside root path', 'v = call nsInside root root',
             'donsInside volumeRoot path (fun (v4', 'donsInside volumeRoot volumeRoot (fun (v4', 'UnixBindChecked'),
            ('unixLeaf', 'mode = load64 parent 32\nv = mode & 128', 'mode = load64 parent 32\nv = mode & 64',
             'band mode6 (lit 0x80)', 'band mode6 (lit 0x40)', 'UnixBindChecked'),
            ('unixLeaf', 'mode = mode | 0xc000', 'mode = mode | 0x8000',
             'band mode11 (lit 0x1ff)) (lit 0xc000)', 'band mode11 (lit 0x1ff)) (lit 0x8000)', 'UnixBindChecked'),
            ('unixLeaf_connect', 'v = mode & 128\nif v == 0 goto denied\nif typ',
             'v = mode & 64\nif v == 0 goto denied\nif typ',
             'band mode25 (lit 0x80)', 'band mode25 (lit 0x40)', 'UnixWriteChecked'),
            ('unixPath_directory', 'bits = mode & 64', 'bits = mode & 128',
             'band mode23 (lit 0x40)', 'band mode23 (lit 0x80)', 'UnixSearchChecked'),
            ('unixPath_copy', 'if total >= 4096 goto tooLong', 'if total >= 4097 goto tooLong',
             'lt (plus len count) (lit 0x1000)', 'lt (plus len count) (lit 0x1001)', 'UnixExtentChecked'),
        ))


if __name__ == '__main__':
    unittest.main()
