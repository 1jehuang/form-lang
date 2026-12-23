"""Process AIO retirement and coordinated proof mutations."""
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
#include <linux/aio_abi.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#define CHECK(ok) do { if (!(ok)) return __LINE__; } while (0)
#define ERROR(call,code) CHECK((call) == -1 && errno == (code))
#include <pthread.h>
#include <stdlib.h>
#include <sys/wait.h>
static int make(aio_context_t *id) {
    *id = 0;
    return syscall(SYS_io_setup, 1L, id);
}
static int valid(aio_context_t id) {
    struct io_event e;
    struct timespec t = {0};
    return syscall(SYS_io_getevents, id, 0L, 1L, &e, &t);
}
static void *worker(void *out) { return (void *)(long)make(out); }
int main(int argc, char **argv) {
    aio_context_t id, other;
    int status;
    if (argc == 2) {
        ERROR(valid(strtoul(argv[1], NULL, 10)), EINVAL);
        for (int i = 0; i < 24; ++i) CHECK(!make(&other));
        puts("aioretire ok");
        return 0;
    }
    // Fill all 24 guest slots across the parent and child. Both exit and
    // successful exec must return their entire share to the pool.
    pthread_t thread;
    void *rc;
    CHECK(!pthread_create(&thread, NULL, worker, &id));
    CHECK(!pthread_join(thread, &rc) && !rc && !valid(id));
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        ERROR(valid(id), EINVAL);
        for (int i = 0; i < 23; ++i) CHECK(!make(&other));
        _exit(0);
    }
    CHECK(waitpid(child, &status, 0) == child && !status && !valid(id));
    for (int i = 0; i < 23; ++i) CHECK(!make(&other));
    char number[32];
    snprintf(number, sizeof number, "%lu", id);
    ERROR(execl("/missing-aioretire", "missing", (char *)NULL), ENOENT);
    CHECK(!valid(id));
    execl(argv[0], argv[0], number, (char *)NULL);
    return 99;
}
'''


class AioRetire(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'aioretire'
        subprocess.run(['cc', '-pthread', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'aioretire ok\n')
        return tmp, binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        tmp, binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/aioretire', binary, '--', '/aioretire'],
                                        cwd=tmp.name, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


class AioRetireProof(unittest.TestCase):
    def test_repinned(self):
        for mod, flow, law, before, after, spec, change in (
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'call aioDrop ok',
             'call aioDrop leader', 'discard pid (fun', 'discard leader (fun'),
            ('Replace', 'ReplaceFlow', 'ExecTimers', 'if ok != 1 goto rollback\n\n# Infallible',
             'if ok != 0 goto rollback\n\n# Infallible', 'eq built one', 'eq built zero'),
            ('Task', 'ScheduleFlow', 'RetireTimers', 'call aioDrop pid',
             'call aioDrop status', 'discard pid (fun', 'discard status (fun'),
            ('Task', 'ScheduleFlow', 'RetireTimers', 'if groupExit != 0 goto group',
             'if groupExit != 1 goto group', 'eq wholeGroup z', 'eq wholeGroup (lit 0x1)'),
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
