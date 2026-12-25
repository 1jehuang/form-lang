"""Slot isolation, last-reference hangup and coordinated PTY mutation tests."""
from pathlib import Path
import subprocess
import unittest

import test_machine


PROBE = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdlib.h>
#include <stdio.h>
#include <errno.h>
#include <sys/ioctl.h>
#include <unistd.h>
#define OK(c) do { if (!(c)) { printf("pty failure %d: %d\n", __LINE__, errno); return 1; } } while (0)
int main(void) {
    int m[8], s, alias, other;
    unsigned id[8];
    const int flags = O_RDWR | O_NOCTTY | O_NONBLOCK | O_CLOEXEC;
    char c, old[64];
    for (int round = 0; round < 3; ++round) {
        for (int i = 0; i < 8; ++i) {
            m[i] = open("/dev/ptmx", flags);
            OK(m[i] >= 0 && ioctl(m[i], TIOCGPTN, &id[i]) == 0);
            for (int j = 0; j < i; ++j) OK(id[i] != id[j]);
            OK(read(m[i], &c, 1) < 0 && errno == EAGAIN);
        }
        OK(unlockpt(m[0]) == 0 && ptsname_r(m[0], old, sizeof old) == 0);
        OK((s = open(old, flags)) >= 0 && (alias = dup(s)) >= 0);
        OK(close(s) == 0 && write(alias, "M", 1) == 1);
        OK((other = open(old, flags)) >= 0 && close(alias) == 0);
        OK(write(other, "N", 1) == 1 && close(other) == 0);
        OK(read(m[0], &c, 1) == 1 && c == 'M');
        OK(read(m[0], &c, 1) == 1 && c == 'N');
        OK(read(m[0], &c, 1) < 0 && errno == EIO);
        OK((s = open(old, flags)) >= 0);
        OK(read(m[0], &c, 1) < 0 && errno == EAGAIN);
        OK(write(s, "discard", 7) == 7);
        OK(close(m[0]) == 0 && read(s, &c, 1) == 0);
        OK(write(s, "x", 1) < 0 && errno == EIO);
        OK(close(s) == 0);
        for (int i = 1; i < 8; ++i) OK(close(m[i]) == 0);
    }
    puts("pty slots ok");
    return 0;
}
'''


class TtyState(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def binary(self):
        path = self.cwd / 'pairs'
        subprocess.run(['cc', '-x', 'c', '-', '-O2', '-o', path], cwd=self.cwd,
                       check=True, input=PROBE.encode(), timeout=30)
        return path

    def test_native(self):
        result = subprocess.run([self.binary()], capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout), (0, b'pty slots ok\n'))

    def test_guest(self):
        kernel = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
        path = self.binary()
        for cpu in ('--kvm', '--tcg'):
            with self.subTest(cpu=cpu):
                result = subprocess.run([kernel, cpu, '--report', '--memory', '256',
                                         '--elf', '/pairs', path, '--', '/pairs'],
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\npty slots ok\n\nForm Kernel: exit 0x0 \n'),
                                 result.stderr)

    def test_repinned(self):
        cases = (
            ('PtyReusable', 'v = load64 h 8\nif v == 0 goto found',
             'v = load64 h 16\nif v == 0 goto found',
             'read64 h (lit 0x8) (fun (v8', 'read64 h (lit 0x10) (fun (v8'),
            ('PtyWiped', 'call kZero p 12288', 'call kZero p 8192',
             'kZero p4 (lit 0x3000)', 'kZero p4 (lit 0x2000)'),
            ('PtyPublished', 'store64 h 1 24', 'store64 h 0 24',
             'write64 h (lit 0x18) (lit 0x1)', 'write64 h (lit 0x18) (lit 0x0)'),
            ('PtyPublished', 'rollback:\ncall ptyDetach h', 'rollback:\ncall ptyDetach p',
             'ptyDetach h (fun (ignored27', 'ptyDetach (plus h (lit 0x30)) (fun (ignored27'),
            ('PtySource', 'v = load64 v 72', 'v = load64 v 80',
             'read64 arena (lit 0x48)', 'read64 arena (lit 0x50)'),
            ('PtySource', 'output = 1\nrestricted:', 'output = 2\nrestricted:',
             '(terminal (lit 0x1))', '(terminal (lit 0x2))'),
            ('PtySource', 'if h == p goto control', 'if h == node goto control',
             'eq h4 ttyConsole', 'eq h4 node'),
            ('PtyBound', 'p = p & 255', 'p = p & 127',
             'band (sat h p) (lit 0xff)', 'band (sat h p) (lit 0x7f)'),
            ('PtyBound', 'v = load64 h 168', 'v = load64 h 176',
             'read64 h (lit 0xa8)', 'read64 h (lit 0xb0)'),
            ('PtyAdmitted', 'x = load64 h 24', 'x = load64 h 40',
             'read64 h (lit 0x18) (fun (x4', 'read64 h (lit 0x28) (fun (x4'),
            ('PtyAdmitted', 'x = flags & 256', 'x = flags & 512',
             'band flags (lit 0x100)', 'band flags (lit 0x200)'),
        )
        baseline = self._valid_frame('TtyState')
        for theorem, line, altered, flow, paired in cases:
            with self.subTest(change=line):
                profile = self.cwd / 'Architecture.form'
                originals = {profile: profile.read_text()}
                try:
                    for name, old, new in [('TtyState.form', line, altered),
                                           ('TtyStateFlow.form', flow, paired)]:
                        path = self.cwd / name
                        originals[path] = path.read_text()
                        self.assertEqual(originals[path].count(old), 1)
                        path.write_text(originals[path].replace(old, new))
                    self._assert_repinned_rejected(baseline, theorem.encode())
                finally:
                    for path, text in originals.items():
                        path.write_text(text)


if __name__ == '__main__':
    unittest.main()
