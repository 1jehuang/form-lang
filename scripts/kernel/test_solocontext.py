"""Already-private Linux contexts. Never request a namespace on the host."""
from pathlib import Path
import subprocess
import unittest

import test_machine

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

static int expect(unsigned long flags, int error) {
    long r = syscall(SYS_unshare, flags);
    return error ? r != -1 || errno != error : r != 0;
}

static void *worker(void *guest) {
    if (expect(0, 0) || expect(CLONE_VM, EINVAL) ||
        expect(CLONE_SIGHAND, EINVAL) || expect(CLONE_THREAD, EINVAL) ||
        expect(CLONE_VM | CLONE_FILES, EINVAL)) return (void *)1;
    if (guest && (expect(CLONE_FILES, EOPNOTSUPP) ||
                  expect(CLONE_FS, EOPNOTSUPP) ||
                  expect(CLONE_NEWUSER, EINVAL))) return (void *)2;
    return NULL;
}

int main(int argc, char **argv) {
    int fd = memfd_create("solo", 0), alias = dup(fd);
    if (fd < 0 || alias < 0 || fcntl(alias, F_SETFD, FD_CLOEXEC) ||
        write(fd, "ab", 2) != 2 || lseek(alias, 0, SEEK_SET)) return 1;
    unsigned long bits[] = {CLONE_VM, CLONE_SIGHAND, CLONE_THREAD,
                            CLONE_FS, CLONE_FILES, CLONE_SYSVSEM};
    for (int i = 0; i < 64; i++) {
        unsigned long f = 0;
        for (int j = 0; j < 6; j++) if (i & (1 << j)) f |= bits[j];
        if (expect(f, 0)) return 2;
    }
    if (expect(CLONE_VFORK, EINVAL) || expect(1UL << 63, EINVAL) ||
        expect(CLONE_FILES | 1, EINVAL)) return 3;
    if (argc > 1 && (expect(CLONE_NEWUSER, EOPNOTSUPP) ||
                     expect(CLONE_NEWNS, EPERM) || expect(CLONE_NEWIPC, EPERM) ||
                     expect(CLONE_NEWNET | CLONE_VM, EPERM))) return 4;
    pthread_t thread;
    void *out;
    if (pthread_create(&thread, NULL, worker, argc > 1 ? argv : NULL) ||
        pthread_join(thread, &out) || out) return 5;
    char a, b;
    if (read(fd, &a, 1) != 1 || read(alias, &b, 1) != 1 || a != 'a' || b != 'b' ||
        fcntl(fd, F_GETFD) != 0 || fcntl(alias, F_GETFD) != FD_CLOEXEC) return 6;
    puts("solo ok");
    return 0;
}
'''


class SoloContext(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_repinned(self):
        for code, bad, plan, changed in (
            ('if nr != 272', 'if nr != 273', 'eq nr (lit 0x110)', 'eq nr (lit 0x111)'),
            ('flags & 0x7e170f80', 'flags & 0x7e170f81', '0x7e170f80', '0x7e170f81'),
            ('call taskAlone leader', 'call taskAlone t', 'scan leader (fun (alone', 'scan t (fun (alone'),
            ('flags & 0x10010900', 'flags & 0x10900', '0x10010900', '0x10900'),
            ('flags & 0x600', 'flags & 0x200', 'band flags (lit 0x600)', 'band flags (lit 0x200)'),
            ('flags & 0x6e120080', 'flags & 0x2e120080', '0x6e120080', '0x2e120080'),
            ('x = load64 leader 48', 'x = load64 leader 40', 'read64 leader (lit 0x30) (fun (parent',
             'read64 leader (lit 0x28) (fun (parent'),
            ('err = 0 -% 95', 'err = 0 -% 22', 'wrap z (lit 0x5f)', 'wrap z (lit 0x16)'),
        ):
            with self.subTest(code=code):
                baseline = self._valid_frame('Clone')
                for file, anchor, old, new in (
                    ('Clone', 'proc unshareContext', code, bad),
                    ('CloneFlow', 'def Plan_cloneCall ' if '272' in code else 'def Plan_unshareContext', plan, changed),
                ):
                    path = self.cwd / (file + '.form')
                    text = path.read_text()
                    i = text.index(old, text.index(anchor))
                    path.write_text(text[:i] + new + text[i + len(old):])
                self._assert_repinned_rejected(baseline, b'checkedSoloEntry' if '272' in code else b'checkedSolo')

    def native(self):
        binary = self.cwd / 'solo'
        subprocess.run(['cc', '-O2', '-pthread', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), timeout=30, check=True)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'solo ok\n')
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/solo', binary, '--', '/solo', 'guest'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)
