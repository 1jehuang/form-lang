"""Private root mount views, native path comparison and repinned proof checks."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <sys/stat.h>
#include <sys/syscall.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(int argc, char **argv) {
    int guest = argc == 2 && !strcmp(argv[1], "guest");
    const char *paths[] = {"/proc/self/mountinfo", "/proc/self/mounts", "/proc/mounts", "/proc/filesystems"};
    const char *rows[] = {"1 1 0:1 / / rw,noatime - tmpfs tmpfs rw\n2 1 0:2 / /proc ro,nosuid,nodev,noexec,noatime - proc proc ro\n", "tmpfs / tmpfs rw,noatime 0 0\nproc /proc proc ro,nosuid,nodev,noexec,noatime 0 0\n",
                          "tmpfs / tmpfs rw,noatime 0 0\nproc /proc proc ro,nosuid,nodev,noexec,noatime 0 0\n", "nodev\ttmpfs\nnodev\tproc\n"};
    struct stat st, target;
    char buf[8192], c;
    CHECK(!lstat(paths[2], &st) && S_ISLNK(st.st_mode));
    CHECK(readlink(paths[2], buf, sizeof buf) == 11 && !memcmp(buf, "self/mounts", 11));
    CHECK(!stat(paths[1], &target));
    for (int i = 0; i < 4; ++i) {
        CHECK(!stat(paths[i], &st) && S_ISREG(st.st_mode) && (st.st_mode & 0777) == 0444);
        if (i == 2) CHECK(st.st_ino == target.st_ino && st.st_dev == target.st_dev);
        int fd = open(paths[i], O_RDONLY);
        CHECK(fd >= 0);
        CHECK(read(fd, buf, 1) == 1 && pread(fd, &c, 1, 0) == 1 && c == buf[0]);
        size_t n = 1;
        while (n < sizeof buf - 1) {
            ssize_t got = read(fd, buf + n, sizeof buf - n - 1);
            CHECK(got >= 0);
            if (!got) break;
            n += got;
        }
        buf[n] = 0;
        if (guest) {
            CHECK(n == strlen(rows[i]) && !memcmp(buf, rows[i], n));
            size_t split = strchr(rows[i], '\n') - rows[i];
            char boundary[2];
            CHECK(pread(fd, boundary, 2, split) == 2 && !memcmp(boundary, rows[i] + split, 2));
            CHECK(read(fd, &c, 1) == 0);
            CHECK(open(paths[i], O_WRONLY) == -1 && errno == EACCES);
        }
        if (i == 3) CHECK(strstr(buf, "nodev\ttmpfs\n") && strstr(buf, "nodev\tproc\n"));
        else CHECK(strchr(buf, ' ') && strchr(buf, '\n'));
        CHECK(close(fd) == 0);
    }
    puts("mountproc ok");
    return 0;
}
'''


class MountProc(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def probe(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'mountproc ok\n')
        return binary, native

    def test_native(self):
        self.probe()

    def test_guest(self):
        binary, native = self.probe()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/probe', binary, '--', '/probe', 'guest'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        self.check_mutations([
            ('ProcBoot', 'PBRegistrationChecked', 'pbMountinfo\nv = call nsAdd p 0x8124',
             'pbMountinfo\nv = call nsAdd p 0x81a4', ('add pbMountinfo (lit 0x8124)',
             'add pbMountinfo (lit 0x81a4)')),
            ('ProcBoot', 'PBRegistrationChecked', '0xa1ff t 11 0', '0xa1ff t 12 0',
             ('pbTarget (lit 0xb)', 'pbTarget (lit 0xc)')),
            ('ProcBoot', 'PBMembershipChecked', 'load64 t 136', 'load64 t 128',
             ('test (lit 0x88)', 'test (lit 0x80)')),
            ('ProcFile', 'ProcMountChecked', 'tag == 18 goto mounts\nif tag == 19', 'tag == 20 goto mounts\nif tag == 19',
             ('eq tag (lit PFHex12) (first pfMounts', 'eq tag (lit PFHex14) (first pfMounts')),
            ('ProcFile', 'ProcMountChecked',
             'goto info\nif tag == 18 goto mounts\nif tag == 19', 'goto mounts\nif tag == 18 goto info\nif tag == 19',
             ('(first pfMountinfo (line pfProcInfo))\n    (eq tag (lit PFHex12) (first pfMounts (line pfProcMount))',
              '(first pfMounts (line pfProcMount))\n    (eq tag (lit PFHex12) (first pfMountinfo (line pfProcInfo))')),
            ('ProcFile', 'ProcMountChecked', 'procByte h 9\nif r == 0', 'procByte h 9\nif r == 1',
             ('PFHex9) (fun (y : V) => eq y (lit PFWord0) bad next', 'PFHex9) (fun (y : V) => eq y (lit PFWord1) bad next')),
            ('ProcFile', 'ProcApiChecked',
             'x = addr pfM7\ngoto emitM7\nrawM7:\nx = addr prM7',
             'x = addr prM7\ngoto emitM7\nrawM7:\nx = addr pfM7',
             ('groups pfM7 prM7', 'groups prM7 pfM7')),
            ('ProcFile', 'PVpvPersistChecked',
             'x = call pvPeer h 25', 'x = call pvPeer h 24',
             ('pvPeer h (lit 0x19)',
              'pvPeer h (lit 0x18)')),
            ('ProcFile', 'PVpvPersistChecked',
             'x = call mtAttached\nif x != 1 goto skip', 'x = call mtAttached\nif x != 0 goto skip',
             ('eq x (lit PFWord1) live skip',
              'eq x (lit PFWord0) live skip')),
            ('ProcFile', 'PVpvPersistChecked',
             'x = call pvPeer h 25\nif x == 0 goto bad', 'x = call pvPeer h 25\nif x == 0 goto skip',
             ('pvPeer h (lit 0x19) (check (finish ppTail))',
              'pvPeer h (lit 0x19) (fun (x : V) => eq x (lit PFWord0) skip (finish ppTail))')),
        ])

    def check_mutations(self, cases):
        for file in HERE.glob('*.form'):
            shutil.copyfile(file, self.cwd / file.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        previous = None
        for module, failed, old, new, pair in cases:
            source = self.cwd / (module + '.form')
            plans = self.cwd / (module + 'Flow.form')
            code = (HERE / source.name).read_text()
            flow = (HERE / plans.name).read_text()
            source.write_text(code)
            plans.write_text(flow)
            profile.write_bytes(original)
            frame = self.cwd / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', source.name, frame], cwd=self.cwd,
                                      capture_output=True, timeout=600)

            # A successful frame checks the full peer set. Consecutive
            # mutations of one root share only that pristine result, and
            # only after checking the compiler and every input again.
            inputs = tuple((p.name, sha256(p.read_bytes()).digest())
                           for p in sorted(self.cwd.glob('*.form')))
            key = module, sha256(FORM.read_bytes()).digest(), inputs
            if key != previous:
                frame.unlink(missing_ok=True)
                valid = check()
                self.assertEqual(valid.returncode, 0, valid.stderr)
                good = frame.read_bytes()
                self.assertTrue(good)
                previous = key
            self.assertEqual(frame.read_bytes(), good)
            with self.subTest(change=new):
                self.assertEqual(code.count(old), 2 if old.startswith('procByte h 9') else 1, old)
                source.write_text(code.replace(old, new))
                self.assertEqual(flow.count(pair[0]), 1)
                plans.write_text(flow.replace(*pair))
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module ' + module.encode() + rb' [0-9a-f]{64}$',
                                         b'module ' + module.encode() + b' ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {failed} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)
            # Leave no mutant in the next module's architecture closure.
            source.write_text(code)
            plans.write_text(flow)
            profile.write_bytes(original)


if __name__ == '__main__':
    unittest.main()
