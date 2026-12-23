"""Process timer ABI and coordinated proof mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#define CHECK(ok) do { if (!(ok)) return __LINE__; } while (0)
#define ERROR(call,code) CHECK((call) == -1 && errno == (code))
#include <pthread.h>
#include <stdlib.h>
#include <sys/wait.h>
static int make(int *id) {
    struct sigevent ev = {.sigev_notify = SIGEV_NONE};
    return syscall(SYS_timer_create, CLOCK_MONOTONIC, &ev, id);
}
static int valid(int id) {
    struct itimerspec t;
    return syscall(SYS_timer_gettime, id, &t);
}
static void *worker(void *out) { return (void *)(long)make(out); }
int main(int argc, char **argv) {
    int id, other, status;
    if (argc == 2) {
        ERROR(valid(atoi(argv[1])), EINVAL);
        for (int i = 0; i < 256; ++i) CHECK(!make(&other));
        puts("clockowner ok");
        return 0;
    }
    pthread_t thread;
    void *rc;
    CHECK(!pthread_create(&thread, NULL, worker, &id));
    CHECK(!pthread_join(thread, &rc) && !rc && !valid(id));
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        ERROR(valid(id), EINVAL);
        for (int i = 0; i < 255; ++i) CHECK(!make(&other));
        _exit(0);
    }
    CHECK(waitpid(child, &status, 0) == child && !status && !valid(id));
    for (int i = 0; i < 255; ++i) CHECK(!make(&other));
    char number[32];
    snprintf(number, sizeof number, "%d", id);
    ERROR(execl("/missing-clockowner", "missing", (char *)NULL), ENOENT);
    CHECK(!valid(id));
    execl(argv[0], argv[0], number, (char *)NULL);
    return 99;
}
'''


class ClockOwner(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'clockowner'
        subprocess.run(['cc', '-pthread', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'clockowner ok\n')
        return tmp, binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        tmp, binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/clockowner', binary, '--', '/clockowner'],
                                        cwd=tmp.name, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


class ClockOwnerProof(unittest.TestCase):
    def test_repinned(self):
        for mod, flow, law, before, after, spec, change in (
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'ok = load64 leader 8',
             'ok = load64 leader 16', 'get leader (lit 0x8)', 'get leader (lit 0x10)'),
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'if ok != 1 goto rollback',
             'if ok != 0 goto rollback', 'eq loaded one', 'eq loaded zero'),
            ('Task', 'ScheduleFlow', 'RetireTimers', 'call clockExit pid',
             'call clockExit status', 'expire pid (fun', 'expire status (fun'),
            ('Task', 'ScheduleFlow', 'RetireTimers', 'if ok != 0 goto group',
             'if ok != 1 goto group', 'eq last z', 'eq last (lit 0x1)'),
        ):
            with self.subTest(change=change), tempfile.TemporaryDirectory(
                    dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
                root = Path(tmp)
                for name in ('Architecture', mod, flow, 'Words', 'Frame', 'Samples',
                             'Logic', 'Charges', 'TaskFlow', 'RunQueue'):
                    shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
                frame = root / 'frame'

                def check():
                    return subprocess.run([FORM, '--proof-frame', mod + '.form', frame],
                                          cwd=root, capture_output=True, timeout=30)

                valid = check()
                self.assertEqual(valid.returncode, 0, valid.stderr)
                good = frame.read_bytes()
                for name, old, new in ((mod, before, after), (flow, spec, change)):
                    path = root / (name + '.form')
                    original = path.read_text()
                    self.assertIn(old, original)
                    path.write_text(original.replace(old, new, 1))
                stale = check()
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                profile = root / 'Architecture.form'
                profile.write_text(re.sub(rf'(?m)^module {mod} [0-9a-f]{{64}}$',
                                          f'module {mod} {digest[1].decode()}', profile.read_text()))
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration checked{law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
