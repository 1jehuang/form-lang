"""A signal interrupting FIFO open must not leave a reader behind."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <unistd.h>

static volatile sig_atomic_t seen;
static void caught(int sig) { seen = sig; }

int main(void) {
    const char *path = "interrupted.fifo";
    struct sigaction action = {.sa_handler = caught};
    struct itimerval timer = {.it_value = {.tv_usec = 100000}};
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGALRM, &action, NULL)) return 1;
    if (mknodat(AT_FDCWD, path, S_IFIFO | 0600, 0)) return 2;
    if (setitimer(ITIMER_REAL, &timer, NULL)) return 3;
    if (openat(AT_FDCWD, path, O_RDONLY) != -1 || errno != EINTR || seen != SIGALRM) return 4;
    puts("EINTR");
    if (openat(AT_FDCWD, path, O_WRONLY | O_NONBLOCK) != -1 || errno != ENXIO) return 5;
    puts("ENXIO");
    return unlink(path) != 0;
}
'''


class FifoInterrupt(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'fifointerrupt'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'EINTR\nENXIO\n'), result.stderr)
        return binary, result.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/fifointerrupt', binary, '--', '/fifointerrupt'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_interrupt(self):
        for name in ('Architecture', 'Pending', 'PendingFlow', 'SignalWaitLaw',
                     'Samples', 'Frame', 'Logic', 'Words', 'Charges'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        arch = self.cwd / 'Architecture.form'
        pinned = arch.read_text()
        frame = self.cwd / 'frame'

        def check(module):
            return subprocess.run([FORM, '--proof-frame', module + '.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=45)

        for module, proc, segment, before, after, plan, changed, expected in (
            ('Pending', 'signalQueue', 'signalQueue_wake',
             'call fifoAbort t', 'call fifoAbort current',
             'abort t (fun', 'abort current (fun', 'RetryAbort'),
            ('Pending', 'signalQueue', 'signalQueue_wake',
             'if state != 2 goto done', 'if state != 4 goto done',
             'eq status (lit 0x2)', 'eq status (lit 0x4)', 'RetryAbort'),
            ('Pending', 'signalQueue', 'signalQueue_wake',
             'if value != 128 goto cancel', 'if value != 128 goto interrupt',
             'done)) cancel));', 'done)) interrupt));', 'RetryAbort'),
        ):
            with self.subTest(expected=expected, mutation=after):
                arch.write_text(pinned)
                source = self.cwd / (module + '.form')
                flow = self.cwd / (module + 'Flow.form')
                for path in (source, flow):
                    shutil.copyfile(HERE / path.name, path)
                good = check(module)
                self.assertEqual(good.returncode, 0, good.stderr)
                verified = frame.read_bytes()
                self.assertTrue(verified)
                if segment == proc:
                    head = rf'^flow {proc} (\w+)'
                else:
                    cut = segment.removeprefix(proc + '_')
                    head = rf'^cut {proc} {cut} (\w+)'
                model, = re.findall(head, pinned, re.M)
                for path, label, old, new in (
                    (source, 'proc ' + proc + ' ', before, after),
                    (flow, 'def ' + model + ' ', plan, changed),
                ):
                    if old is not None:
                        prefix, marker, tail = path.read_text().partition(label)
                        self.assertTrue(marker)
                        self.assertIn(old, tail)
                        path.write_text(prefix + marker + tail.replace(old, new, 1))
                stale = check(module)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), verified)
                updated, count = re.subn(r'(?m)^module ' + module + r' [0-9a-f]{64}$',
                                         'module ' + module + ' ' + digest[1].decode(), pinned)
                self.assertEqual(count, 1)
                arch.write_text(updated)
                rejected = check(module)
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {expected} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), verified)


if __name__ == '__main__':
    unittest.main()
