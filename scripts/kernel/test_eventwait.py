"""x86-64 Linux event wait ABI and repinned mask proof regressions."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = FORM.parent / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <unistd.h>
static int ep;
static void probe(long nr, void *ts, void *mask, long size, int count) {
    struct epoll_event out = {0};
    errno = 0;
    long r = syscall(nr, ep, &out, count, ts, mask, size);
    printf("%ld %d %u %llx\n", r, errno, out.events, (unsigned long long)out.data.u64);
}
int main(void) {
    long zero[2] = {0}, shortwait[2] = {0,1}, bad[2] = {0,1000000000}, neg[2] = {-1,0};
    unsigned long empty = 0, unmaskable = 0x40100;
    ep = epoll_create1(EPOLL_CLOEXEC);
    int fd = eventfd(2, EFD_CLOEXEC | EFD_NONBLOCK | EFD_SEMAPHORE);
    if (ep < 0 || fd < 0 || fcntl(ep,F_GETFD)!=1 || fcntl(fd,F_GETFD)!=1 ||
        fcntl(fd,F_GETFL)!=(O_RDWR|O_NONBLOCK) || fcntl(ep,F_GETFL)!=O_RDWR) return 1;
    if (eventfd(0,4)!=-1 || errno!=EINVAL || epoll_create1(1)!=-1 || errno!=EINVAL) return 2;
    probe(441, zero, NULL, 123, 1);
    probe(441, shortwait, &empty, 8, 1);
    if (shortwait[1]!=1) return 3;
    probe(441, zero, NULL, 8, 0);
    probe(441, zero, NULL, 8, 178956971);
    struct epoll_event in = {.events=EPOLLIN, .data.u64=0x12345678abcdef00ULL};
    if (epoll_ctl(ep, EPOLL_CTL_ADD, fd, &in)) return 4;
    probe(441, (void*)1, NULL, 8, 1);
    probe(441, bad, NULL, 8, 1);
    probe(441, neg, NULL, 8, 1);
    probe(441, zero, &empty, 7, 1);
    probe(441, zero, (void*)1, 8, 1);
    probe(281, NULL, &empty, 16, 1);
    probe(281, NULL, (void*)1, 8, 1);
    probe(281, NULL, &empty, 8, 1);
    probe(441, NULL, &unmaskable, 8, 1);
    probe(441, shortwait, &empty, 8, 1);
    eventfd_t v;
    for (int i=0;i<2;i++) if (eventfd_read(fd,&v) || v!=1) return 5;
    probe(441, zero, &empty, 8, 1);
}
'''


class EventWait(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'eventwait'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=10)
        none = b'0 0 0 0\n'
        errors = b''.join(f'-1 {e} 0 0\n'.encode() for e in (22,22,14,22,22,22,14,22,14))
        self.assertEqual(native, none*2 + errors + b'1 0 1 12345678abcdef00\n'*3 + none)
        return binary, native

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/eventwait', binary, '--', '/eventwait'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for peer in HERE.glob('*.form'):
                shutil.copyfile(peer, root / peer.name)
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Event.form', frame],
                                      cwd=root, capture_output=True, timeout=600)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            for code, bad, plan, changed, declaration in (
                ('441 goto unsupported', '442 goto unsupported', '', '', 'ArchFlow_eventCall'),
                ('if ticks == 0', 'if ticks == 1', '', '', 'ArchFlow_eventCall_lookup'),
                ('userOk sig 8 0', 'userOk sig 7 0', 'userOk sig (lit 0x8)',
                 'userOk sig (lit 0x7)', 'EventMaskFaultChecked'),
                ('if r != 8 goto invalid\np = load64 d 8', 'if r != 7 goto invalid\np = load64 d 8',
                 '', '', 'ArchFlow_eventCall_lookup'),
                ('0xfffffffffffbfeff', '0xffffffffffffffff', '0xfffffffffffbfeff',
                 '0xffffffffffffffff', 'EventMaskChangedChecked'),
                ('store64 state 1 40', 'store64 state 0 40',
                 'write64 state (lit 0x28) (lit 0x1)', 'write64 state (lit 0x28) (lit 0x0)',
                 'EventMaskChangedChecked'),
                ('store64 p t\nstore64 p 0 40', 'store64 p t\nstore64 p 1 40',
                 'write64 state (lit 0x28) z', 'write64 state (lit 0x28) (lit 0x1)',
                 'EventRestoreChecked'),
                ('if r == 0xfffffffffffff000 goto rescan', 'if r == 0xfffffffffffff001 goto rescan',
                 'eq result (lit 0xfffffffffffff000)', 'eq result (lit 0xfffffffffffff001)',
                 'EventRestoreChecked'),
            ):
                with self.subTest(code=code):
                    profile.write_bytes(pinned)
                    for file, old, new in [('Event.form', code, bad), ('EventFlow.form', plan, changed)]:
                        text = (HERE / file).read_text()
                        if old:
                            self.assertEqual(text.count(old), 1)
                            text = text.replace(old, new)
                        (root / file).write_text(text)
                    # Synchronize even the explicit proof continuations. Only the
                    # independent hypotheses and required outcomes stay fixed.
                    law = (HERE / 'EventWaitLaw.form').read_text()
                    original = law
                    if plan.startswith('userOk'):
                        law = law.replace('userOk p (lit 0x8)', 'userOk p (lit 0x7)').replace(
                            'step1 (userOk sig (lit 0x8)', 'step1 (userOk sig (lit 0x7)')
                    elif plan.startswith('0x'):
                        law = law.replace('band x (lit WaitLit' + plan, 'band x (lit ' + changed)
                    elif plan.startswith('write64'):
                        law = law.replace('let install := fun (x y : V) => write64 state (lit WaitLit0x30) y (' + plan,
                                          'let install := fun (x y : V) => write64 state (lit WaitLit0x30) y (' + changed)
                        law = law.replace('write64 state z x (' + plan, 'write64 state z x (' + changed)
                    elif plan.startswith('eq result'):
                        law = law.replace('let choose := eq r (lit 0xfffffffffffff000)',
                                          'let choose := eq r (lit 0xfffffffffffff001)')
                    if plan:
                        self.assertNotEqual(law, original)
                    (root / 'EventWaitLaw.form').write_text(law)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    profile.write_bytes(re.sub(rb'(?m)^module Event [0-9a-f]{64}$',
                                               b'module Event ' + digest[1], pinned))
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f"declaration {declaration} failed type checking\n".encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
