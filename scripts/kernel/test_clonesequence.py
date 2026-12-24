"""Clone rseq inheritance and x86-64 Linux comparison."""
import subprocess
import unittest

import os
from pathlib import Path
import re
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


# Use libc's active TLS registration and its negotiated length.
PROBE = r'''
#define _GNU_SOURCE
#include <pthread.h>
#include <stdio.h>
#include <sys/rseq.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
static struct rseq *area(void) {
    return (struct rseq *)((char *)__builtin_thread_pointer() + __rseq_offset);
}
static int cycle(void) {
    struct rseq *p = area();
    return !__rseq_size || (int)p->cpu_id < 0 ||
        syscall(SYS_rseq, p, __rseq_size < 32 ? 32 : __rseq_size, RSEQ_FLAG_UNREGISTER, RSEQ_SIG) ||
        syscall(SYS_rseq, p, __rseq_size < 32 ? 32 : __rseq_size, 0, RSEQ_SIG);
}
static void *worker(void *parent) {
    return area() != parent && !cycle() ? parent : NULL;
}
static int reap(pid_t pid) {
    int status;
    return pid < 0 || waitpid(pid, &status, 0) != pid || status || cycle();
}
int main(void) {
    if (cycle()) return 1;
    pid_t pid = fork();
    if (!pid) _exit(cycle());
    if (reap(pid)) return 2;
    pthread_t t;
    void *result;
    if (pthread_create(&t, NULL, worker, area()) || pthread_join(t, &result) ||
        result != area() || cycle()) return 3;
    pid = vfork();
    if (!pid) _exit(0);
    if (reap(pid)) return 4;
    puts("sequence-ok");
}
'''

class CloneSequence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def frame(self, status):
        result = subprocess.run([FORM, '--proof-frame', 'Clone.form', 'frame'],
                                cwd=self.cwd, capture_output=True, timeout=600)
        self.assertEqual(result.returncode, status, result.stderr)
        return result.stderr

    def test_guards(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        self.frame(0)
        frame = self.cwd / 'frame'
        good = frame.read_bytes()
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_text()
        for code, bad, plan, changed in (
            ('if policy == cloneFork goto sequenceReady', 'if policy == cloneVfork goto sequenceReady',
             'eq policy (lit 0x11) overrides (clear', 'eq policy (lit 0x4111) overrides (clear'),
            ('store64 child 0 456', 'store64 parent 0 456',
             'clear (lit 0x1c8)', 'put parent (lit 0x1c8) z'),
            ('store64 child 0 464', 'store64 child 0 472',
             'clear (lit 0x1d0)', 'clear (lit 0x1d8)'),
            ('store64 child 0 464', 'store64 child 1 464', None, None),
        ):
            with self.subTest(code=code):
                profile.write_text(pinned)
                for module, old, new in [('Clone', code, bad), ('CloneFlow', plan, changed)]:
                    if old:
                        path = self.cwd / (module + '.form')
                        text = (HERE / path.name).read_text()
                        self.assertEqual(text.count(old), 1)
                        path.write_text(text.replace(old, new))
                    else:
                        shutil.copyfile(HERE / 'CloneFlow.form', self.cwd / 'CloneFlow.form')
                stale = self.frame(1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale)
                self.assertIsNotNone(digest, stale)
                profile.write_text(re.sub(r'(?m)^module Clone \w+$',
                                          'module Clone ' + digest[1].decode(), pinned))
                name = b'CloneSequenceChecked' if plan else b'ArchFlow_cloneCall_snapshot'
                self.assertEqual(self.frame(1), b'declaration ' + name + b' failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-pthread', '-O2', '-fno-stack-protector',
                        '-x', 'c', '-', '-o', binary], input=PROBE.encode(), check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=15)
        self.assertEqual(output, b'sequence-ok\n')
        return binary, output

    def test_linux(self):
        self.native()

    def test_guest(self):
        kernel = HERE.parents[1] / '.lake/serverless/form-kernel'
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([kernel, backend, '--report', '--memory', '256',
                                         '--elf', '/probe', binary, '--', '/probe'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == "__main__":
    unittest.main()
