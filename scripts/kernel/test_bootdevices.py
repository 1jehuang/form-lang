"""Boot device order, fail-closed registration and Linux device identities."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <unistd.h>

static int device(const char *path, unsigned maj, unsigned min) {
    struct stat st;
    return !stat(path, &st) && S_ISCHR(st.st_mode) && st.st_rdev == makedev(maj, min);
}
int main(void) {
    struct stat st;
    if (stat("/dev/shm", &st) || !S_ISDIR(st.st_mode) ||
        stat("/dev/pts", &st) || !S_ISDIR(st.st_mode)) return 1;
    if (!device("/dev/tty", 5, 0) || !device("/dev/ptmx", 5, 2) ||
        !device("/dev/pts/ptmx", 5, 2)) return 2;
    int fd = open("/dev/ptmx", O_RDWR | O_NOCTTY);
    unsigned n;
    if (fd < 0 || ioctl(fd, TIOCGPTN, &n)) return 3;
    char path[64];
    snprintf(path, sizeof path, "/dev/pts/%u", n);
    if (!device(path, 136 + n / 256, n % 256) || close(fd)) return 4;
    puts("boot devices ok");
    return 0;
}
'''


class BootDevices(unittest.TestCase):
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'bootdevices'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=10)
        self.assertEqual(output, b'boot devices ok\n')
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/bootdevices', binary, '--', '/bootdevices'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        shm = 'p = addr nsShm\nv = call nsDir p 0x43ff\nif v == 0 goto bad\n'
        tty = 'v = call ptyNodes\nif v == 0 goto bad\n'
        for law, old, new, plan, changed in (
            (b'BootStopChecked', shm + tty, tty + shm,
             'let terminals := ptyNodes (fun (ok : V) => requireNode ok procDirs);\n'
             '  let scratch := directory nsShm (lit 0x43ff) (fun (node : V) => requireNode node terminals);',
             'let memory := directory nsShm (lit 0x43ff) (fun (node : V) => requireNode node procDirs);\n'
             '  let scratch := ptyNodes (fun (ok : V) => requireNode ok memory);'),
            (b'BootStopChecked', 'v = call ptyNodes\nif v == 0 goto bad', 'v = call ptyNodes',
             'requireNode ok procDirs', 'procDirs'),
            (b'BootOrderChecked', 'store64 s 1 40', 'store64 s 2 40',
             'write64 nsState (lit 0x28) (lit 0x1)', 'write64 nsState (lit 0x28) (lit 0x2)'),
        ):
            with self.subTest(law=law):
                baseline = self._valid_frame('Names')
                for name, before, after in [('Names.form', old, new),
                                            ('NamesFlow.form', plan, changed)]:
                    path = self.cwd / name
                    text = path.read_text()
                    self.assertEqual(text.count(before), 1)
                    path.write_text(text.replace(before, after))
                self._assert_repinned_rejected(baseline, law)
