"""Read-only snapshot ownership across dup/fork/EOF, reuse and coherent repins."""
from pathlib import Path
import subprocess
import unittest

import test_machine


PROBE = r"""
#define _GNU_SOURCE
#include <fcntl.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>
#define OK(c) do { if (!(c)) { printf("snapshot failure %d: %d\n", __LINE__, errno); return 1; } } while (0)
int main(int argc, char **argv) {
    const char *path = "/proc/self/comm";
    char buf[64] = {0}, ref[64];
    int all[64];
    for (int i = 0; i < 64; i++) OK((all[i] = open(path, O_RDONLY | O_CLOEXEC)) >= 0);
    int other = dup(all[0]);
    OK(other >= 0 && close(all[0]) == 0);
    if (argc > 1) OK(open(path, O_RDONLY) < 0 && errno == ENFILE);
    ssize_t n = pread(other, ref, sizeof ref, 0);
    OK(n >= 4 && n <= 16 && ref[n - 1] == '\n');
    OK(lseek(other, 0, SEEK_CUR) == 0);
    OK(syscall(SYS_read, other, (void *)1, 2) == -1 && errno == EFAULT);
    OK(lseek(other, 0, SEEK_CUR) == 0);
    OK(read(other, buf, 1) == 1 && buf[0] == ref[0]);
    int child = fork(), st;
    OK(child >= 0);
    if (!child) _exit(read(other, buf, 1) == 1 && buf[0] == ref[1] ? 0 : 1);
    OK(waitpid(child, &st, 0) == child && st == 0);
    OK(lseek(other, 0, SEEK_CUR) == 2);
    struct iovec v[] = {{buf, 1}, {buf + 1, sizeof(buf) - 1}};
    OK(readv(other, v, 2) == n - 2 && !memcmp(buf, ref + 2, n - 2));
    OK(read(other, buf, 1) == 0 && pread(other, buf, 1, n) == 0);
    OK(close(other) == 0);
    for (int i = 0; i < 160; ++i) {
        int fd = open(i % 2 ? path : "/proc/self/status", O_RDONLY);
        OK(fd >= 0);
        ssize_t r = read(fd, buf, sizeof buf);
        if (i % 2) OK(r == n && !memcmp(buf, ref, n));
        else OK(r == sizeof buf && !memcmp(buf, "Name:", 5));
        OK(close(fd) == 0);
    }
    for (int i = 1; i < 64; i++) {
        OK(read(all[i], buf, sizeof buf) == n && !memcmp(buf, ref, n));
        OK(close(all[i]) == 0);
    }
    puts("snapshot slots ok");
    return 0;
}
"""


class ProcFile(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def binary(self):
        path = self.cwd / 'snapshots'
        subprocess.run(['cc', '-x', 'c', '-', '-O2', '-o', path], cwd=self.cwd,
                       check=True, input=PROBE.encode(), timeout=30)
        return path

    def test_native(self):
        result = subprocess.run([self.binary()], capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout), (0, b'snapshot slots ok\n'))

    def test_guest(self):
        kernel = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
        path = self.binary()
        for cpu in ('--kvm', '--tcg'):
            with self.subTest(cpu=cpu):
                result = subprocess.run([kernel, cpu, '--report', '--memory', '256',
                                         '--elf', '/snapshots', path, '--', '/snapshots', 'check-limits'],
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\nsnapshot slots ok\n\nForm Kernel: exit 0x0 \n'),
                                 result.stderr)

    def test_repinned(self):
        cases = (
            ('CPTagChecked', 'tag = call procTag node', 'tag = call procTag 0',
             'boot node (fun (p', 'boot z (fun (p'),
            ('CPTagChecked', 'tag = call pgTag node', 'tag = call pgTag 0',
             'numeric node (fun', 'numeric z (fun'),
            ('CPNodeChecked', 'if tag < 20 goto base', 'if tag < 21 goto base',
             'lt tag (lit PFHex14) (base', 'lt tag (lit 0x15) (base'),
            ('CPNodeChecked', 'if tag >= 32 goto self', 'if tag >= 33 goto self',
             'lt tag (lit PFHex20) checked', 'lt tag (lit 0x21) checked'),
            ('CPNodeChecked', 'v = call cgView h tag key', 'v = call cgView h tag 0',
             'view h tag key done', 'view h tag (lit 0x0) done'),
            ('ProcPrivate', 'if tag != 24 goto readonly', 'if tag != 25 goto readonly',
             'eq tag (lit PFHex18) cg ro', 'eq tag (lit 0x19) cg ro'),
            ('ProcPrivate', 'if tag != 24 goto readonly', 'if tag != 22 goto readonly',
             'eq tag (lit PFHex18) cg ro', 'eq tag (lit 0x16) cg ro'),
            ('ProcPublished', 'fdInstall num node flags 22', 'fdInstall num node flags 23',
             'fdInstall num node flags (lit PFHex16)', 'fdInstall num node flags (lit 0x17)'),
            ('CPPushChecked', 'if pos == 0 goto slot', 'if pos == 1 goto slot',
             'eq pos z live', 'eq pos (lit 0x1) live'),
            ('CPPushChecked', 'node = load64 desc\ntag', 'node = load64 desc 8\ntag',
             'read64 desc z (fun (node', 'read64 desc (lit 0x8) (fun (node'),
            ('CPPushChecked', 'if tag == 24 goto migrate', 'if tag == 25 goto migrate',
             'eq tag (lit PFHex18)\n        (inspect', 'eq tag (lit 0x19)\n        (inspect'),
            ('CPPushChecked', 'key = call cgInspect node 1\nif key == 0xffffffffffffffff goto bad\nresult = call cgMove',
             'key = call cgInspect node 1\nif key != 0xffffffffffffffff goto bad\nresult = call cgMove',
             'eq key miss bad\n          (move key buf count (fun (v : V) => ret v))',
             'eq key miss (move key buf count (fun (v : V) => ret v)) bad'),
            ('CPPushChecked', 'result = call cgMove key buf count', 'result = call cgMove key buf pos',
             'move key buf count', 'move key buf pos'),
            ('ProcPosition', 'v = call procPush desc buf count pos', 'v = call procPush desc buf count 0',
             'procPush desc buf count pos (fun (pushed', 'procPush desc buf count (lit 0x0) (fun (pushed'),
            ('ProcMatched', 'owner = load64 h 16', 'owner = load64 h 24',
             'read64 h (lit PFHex10) (fun (owner6', 'read64 h (lit 0x18) (fun (owner6'),
            ('ProcPrivate', 'flags & 0x203', 'flags & 3', 'band flags (lit PFHex203)', 'band flags (lit 0x3)'),
            ('ProcPrivate', 'kZero buf 131072', 'kZero buf 4096',
             'kZero buf6 (lit PFHex20000)', 'kZero buf6 (lit 0x1000)'),
            ('ProcPublished', 'result != 1', 'result != 0',
             'eq result16 (lit PFWord1)', 'eq result16 (lit 0x0)'),
            ('ProcPublished', 'store64 h desc 16', 'store64 h desc 8',
             'write64 h (lit PFHex10) desc20', 'write64 h (lit 0x8) desc20'),
            ('ProcReleased', 'store64 h 0 16', 'store64 h 0 24',
             'write64 h2 (lit PFHex10)', 'write64 h2 (lit 0x18)'),
            ('ProcPosition', 'writing != 0', 'writing != 1',
             'eq writing (lit PFWord0)', 'eq writing (lit 0x1)'),
            ('ProcSpan', 'n > 131072', 'n > 131073', 'lt (lit PFHex20000) n9', 'lt (lit 0x20001) n9'),
            ('ProcCopy', 'userOk buf n 1', 'userOk buf n 0',
             'userOk buf n (lit PFWord1)', 'userOk buf n (lit 0x0)'),
            ('ProcCopy', 'store64 desc v 8', 'store64 desc v 16',
             'write64 desc (lit PFHex8)', 'write64 desc (lit 0x10)'),
        )
        baseline = self._valid_frame('ProcFile')
        for theorem, line, altered, flow, paired in cases:
            with self.subTest(change=line):
                profile = self.cwd / 'Architecture.form'
                originals = {profile: profile.read_text()}
                try:
                    for name, old, new in [('ProcFile.form', line, altered),
                                           ('ProcFileFlow.form', flow, paired)]:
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
