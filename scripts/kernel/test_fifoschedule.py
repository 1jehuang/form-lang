"""Named FIFO scheduler differential and coordinated source/plan mutations."""
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) _exit(__LINE__); } while (0)
static const char path[] = "fifo-schedule";
static int ready[2];
static void notify(void) { CHECK(write(ready[1], "!", 1) == 1); }
static void await(void) {
    char c;
    CHECK(read(ready[0], &c, 1) == 1 && c == '!');
    // Allow the announcing thread to enter its blocking syscall.
    for (int i = 0; i < 4; ++i) CHECK(!sched_yield());
}
static void no_readers(void) {
    errno = 0;
    CHECK(open(path, O_WRONLY | O_NONBLOCK) == -1 && errno == ENXIO);
}
static void *blocked(void *unused) {
    notify();
    open(path, O_RDONLY); // No writer in this phase, even after SIGKILL.
    _exit(111);
}
static void kill_group(void) {
    int status;
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        pthread_t sibling;
        CHECK(!pthread_create(&sibling, NULL, blocked, NULL));
        blocked(NULL);
    }
    await();
    await();
    CHECK(!kill(child, SIGKILL));
    CHECK(waitpid(child, &status, 0) == child);
    CHECK(WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL);
    no_readers(); // Neither the signalled task nor its sibling may linger.
}
static void transfer(int writer_first) {
    int status;
    pid_t child = fork();
    CHECK(child >= 0);
    // The child always announces the first blocking open. Reverse the
    // endpoints so that either a reader or a writer may need resuming.
    if (!child) notify();
    else await();
    int writer = child ? !writer_first : writer_first;
    int fd = open(path, writer ? O_WRONLY : O_RDONLY);
    CHECK(fd >= 0);
    if (writer) {
        await();
        CHECK(write(fd, "Q", 1) == 1);
    } else {
        char c;
        notify();
        CHECK(read(fd, &c, 1) == 1 && c == 'Q');
        CHECK(read(fd, &c, 1) == 0);
    }
    CHECK(!close(fd));
    if (!child) _exit(0);
    CHECK(waitpid(child, &status, 0) == child && status == 0);
    no_readers();
}
int main(void) {
    CHECK(!syscall(SYS_mknodat, AT_FDCWD, path, S_IFIFO | 0600, 0));
    CHECK(!pipe(ready));
    no_readers();
    transfer(0);
    kill_group();
    transfer(1); // Reuse slots after group death.
    CHECK(!close(ready[0]) && !close(ready[1]) && !unlink(path));
    puts("fifo schedule ok");
    return 0;
}
'''


class FifoSchedule(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'fifoschedule'
        subprocess.run(['cc', '-O2', '-pthread', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        with subprocess.Popen([binary], cwd=self.cwd, stdout=subprocess.PIPE,
                              start_new_session=True) as proc:
            try:
                out, _ = proc.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.communicate()
                raise
            self.assertEqual((proc.returncode, out), (0, b'fifo schedule ok\n'))
        return binary, out

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/fifoschedule', binary, '--', '/fifoschedule'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'Task', 'ScheduleFlow', 'Words', 'Frame',
                     'Samples', 'Logic', 'Charges', 'TaskFlow', 'RunQueue'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        frame = self.cwd / 'frame'
        profile = self.cwd / 'Architecture.form'
        original = profile.read_text()

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Task.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for law, before, after, plan, changed in (
            ('activeDispatchChecked', 'call fifoResume t', 'call fifoResume frame',
             'fifo thread (fun (pending', 'fifo frame (fun (pending'),
            ('activeDispatchChecked', '0xffffffffffffeffc', '0xffffffffffffeffd',
             '0xffffffffffffeffc', '0xffffffffffffeffd'),
            ('activeDispatchChecked', 'if value != 0xffffffffffffeffc', 'if value == 0xffffffffffffeffc',
             '(syscall frame finish) (finish pending)', '(finish pending) (syscall frame finish)'),
            ('checkedFifoRetry', 'store64 t TASK_RETRY', 'store64 t TASK_RUN',
             'store thread z (lit 0x2) (ret one)', 'store thread z (lit 0x1) (ret one)'),
            ('checkedRetireTimers', 'call fifoAbort t', 'call fifoAbort g',
             'abort thread (fun', 'abort leader (fun'),
            ('checkedRetireTimers', 'call fifoAbort g', 'call fifoAbort pid',
             'abort leader (fun', 'abort pid (fun'),
            ('checkedFifoSweep', 'call fifoAbort other', 'call fifoAbort g',
             'abort other (fun', 'abort leader (fun'),
            ('checkedFifoSweep', 'if owner != g goto child', 'if owner != other goto child',
             'eq owner leader (abort', 'eq owner other (abort'),
            ('checkedFifoSweep', 'call fifoAbort other\nstore64 other 0',
             'store64 other 0\ncall fifoAbort other',
             'abort other (fun (ignored : V) => store other z z advance)',
             'store other z z (abort other (fun (ignored : V) => advance))'),
            ('checkedFifoAdvance', 'if i < TASK_COUNT goto scan\nif pid',
             'if i < 255 goto scan\nif pid', 'lt nextIndex (lit 0x100)', 'lt nextIndex (lit 0xff)'),
        ):
            with self.subTest(change=changed):
                profile.write_text(original)
                for name, old, new in (('Task.form', before, after), ('ScheduleFlow.form', plan, changed)):
                    text = (HERE / name).read_text()
                    self.assertEqual(text.count(old), 1, old)
                    (self.cwd / name).write_text(text.replace(old, new))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                profile.write_text(re.sub(r'(?m)^module Task [0-9a-f]{64}$',
                                          'module Task ' + digest[1].decode(), original))
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
