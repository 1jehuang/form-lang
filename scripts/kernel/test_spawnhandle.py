"""Compare process-leader pidfd creation and consumption with native Linux."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

EXPECTED = ('clone3 exit=31\nclone exit=32\nEFAULT EINVAL no child\n'
            'pidfd_spawn exit=43\nENOENT no child\n')
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/sched.h>
#include <poll.h>
#include <spawn.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

_Static_assert(offsetof(struct clone_args, pidfd) == 8, "clone3 pidfd ABI");
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define EMPTY() CHECK(waitpid(-1, NULL, WNOHANG) == -1 && errno == ECHILD)

static int consume(const char *name, int fd, pid_t pid) {
    CHECK(fd >= 0 && fcntl(fd, F_GETFD) == FD_CLOEXEC);
    struct pollfd p = {.fd = fd, .events = POLLIN};
    CHECK(poll(&p, 1, 5000) == 1 && p.revents == POLLIN);
    siginfo_t info = {0};
    CHECK(waitid(P_PIDFD, fd, &info, WEXITED) == 0);
    CHECK(info.si_signo == SIGCHLD && info.si_code == CLD_EXITED);
    CHECK(info.si_pid > 0 && (!pid || info.si_pid == pid));
    printf("%s exit=%d\n", name, info.si_status);
    CHECK(waitid(P_PIDFD, fd, &info, WEXITED) == -1 && errno == ECHILD);
    CHECK(close(fd) == 0);
    EMPTY();
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "child")) return 43;
    CHECK(argc == 1);
    int fd = -1, tid = -2;
    int free_slot = dup(1);
    CHECK(free_slot >= 0 && close(free_slot) == 0);
    struct clone_args args = {.flags = CLONE_PIDFD | CLONE_PARENT_SETTID,
        .pidfd = (unsigned long)&fd, .parent_tid = (unsigned long)&tid,
        .exit_signal = SIGCHLD};
    long pid = syscall(SYS_clone3, &args, sizeof args);
    if (!pid) _exit(fd == -1 && tid == -2 &&
                    fcntl(free_slot, F_GETFD) == -1 && errno == EBADF ? 31 : 91);
    CHECK(pid > 0 && fd == free_slot && tid == pid && !consume("clone3", fd, pid));

    /* Exercise the successful fd zero case too. */
    CHECK(close(0) == 0);
    fd = -1;
    pid = syscall(SYS_clone, CLONE_PIDFD | SIGCHLD, NULL, &fd, NULL, 0UL);
    if (!pid) _exit(fd == -1 && fcntl(0, F_GETFD) == -1 && errno == EBADF ? 32 : 92);
    CHECK(pid > 0 && fd == 0 && !consume("clone", fd, pid));

    tid = -2;
    args.pidfd = 1;
    pid = syscall(SYS_clone3, &args, sizeof args);
    if (!pid) _exit(93);
    CHECK(pid == -1 && errno == EFAULT && tid == -2);
    EMPTY();
    args.pidfd = args.parent_tid;
    pid = syscall(SYS_clone3, &args, sizeof args);
    if (!pid) _exit(94);
    CHECK(pid == -1 && errno == EINVAL && tid == -2);
    EMPTY();
    pid = syscall(SYS_clone, CLONE_PIDFD | CLONE_PARENT_SETTID | SIGCHLD,
                  NULL, &tid, NULL, 0UL);
    if (!pid) _exit(95);
    CHECK(pid == -1 && errno == EINVAL && tid == -2);
    EMPTY();
    CHECK(fcntl(0, F_GETFD) == -1 && errno == EBADF);
    puts("EFAULT EINVAL no child");

    char *av[] = {argv[0], "child", NULL}, *env[] = {NULL};
    fd = -1;
    CHECK(pidfd_spawn(&fd, argv[0], NULL, NULL, av, env) == 0);
    CHECK(!consume("pidfd_spawn", fd, 0));
    fd = -1;
    CHECK(pidfd_spawn(&fd, "./spawnhandle-missing", NULL, NULL, av, env) == ENOENT);
    EMPTY();
    puts("ENOENT no child");
    return 0;
}
'''


class SpawnHandle(unittest.TestCase):
    def native(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        (work / 'home').mkdir()
        env = dict(PATH='/usr/bin', LC_ALL='C', HOME=str(work / 'home'), TMPDIR=str(work))
        pin = ['/usr/bin/taskset', '-c', str(min(os.sched_getaffinity(0)))]
        binary = work / 'spawnhandle'
        subprocess.run([*pin, 'cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=source, text=True, cwd=work, env=env, check=True, timeout=30)
        output = subprocess.check_output([*pin, binary], cwd=work, env=env, text=True,
                                         stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT,
                                         timeout=15)
        self.assertEqual(output, EXPECTED)
        return binary, output

    def test_native(self):
        self.native()

    def test_mismatch(self):
        with self.assertRaisesRegex(AssertionError, 'exit=44'):
            self.native(PROBE.replace('return 43;', 'return 44;'))

    def test_guest(self):
        import test_machine
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.elf('/spawnhandle', binary)
                expected = test_machine.FormKernel.banner.decode() + output
                self.assertEqual(app.launch('/spawnhandle'), expected)


class SpawnHandleProof(unittest.TestCase):
    def test_repinned(self):
        import test_machine
        check = test_machine.FormArchitecture()
        self.addCleanup(check.doCleanups)
        check.setUp()
        for module, law, code, bad, plan, drift in (
            ('ProcessFD', 'PDOrigin', 'ptr = load64 args 8', 'ptr = load64 args 16',
             'read64 args14 (lit 0x8)', 'read64 args14 (lit 0x10)'),
            ('ProcessFD', 'PDOrigin', 'ptr = load64 frame Frame_rdx',
             'ptr = load64 frame Frame_rsi', 'read64 frame (lit 0x58) (fun (ptr11',
             'read64 frame (lit 0x50) (fun (ptr11'),
            ('ProcessFD', 'PDOrigin', 'if x == ptr goto invalid', 'if x == args goto invalid',
             'eq x20 ptr17', 'eq x20 args14'),
            ('ProcessFD', 'PDOrigin', 'x = flags & 0x10000\nif x != 0 goto unsupported',
             'x = flags & 0x20000\nif x != 0 goto unsupported',
             'band flags (lit 0x10000)', 'band flags (lit 0x20000)'),
            ('ProcessFD', 'PDCommit', 'call userOk ptr 4 1', 'call userOk ptr 4 0',
             'userOk ptr (lit 0x4) (lit 0x1)', 'userOk ptr (lit 0x4) (lit 0x0)'),
            ('ProcessFD', 'PDCommit', 'fdInstall num 0 0x80002 13', 'fdInstall num 0 2 13',
             'fdInstall num25 (lit 0x0) (lit 0x80002)', 'fdInstall num25 (lit 0x0) (lit 0x2)'),
            ('ProcessFD', 'PDCommit', 'store64 x tid 8', 'store64 x root 8',
             'write64 x29 (lit 0x8) tid', 'write64 x29 (lit 0x8) root'),
            ('ProcessFD', 'PDCommit', 'store32 ptr num', 'store32 ptr tid',
             'write32 ptr (lit 0x0) num27', 'write32 ptr (lit 0x0) tid'),
            ('ProcessFD', 'PDAbort', 'call spaceDrop root', 'call spaceDrop old',
             'spaceDrop root (fun', 'spaceDrop old (fun'),
            ('Clone', 'cloneTicketChecked', 'pdClone frame flags tid root old',
             'pdClone frame flags tid old root', 'ticket frame flags tid root old (fun',
             'ticket frame flags tid old root (fun'),
            ('Clone', 'cloneTicketChecked', 'if err == 0 goto initialize',
             'if err == 1 goto initialize', 'eq rc (lit 0x0) (zero child',
             'eq rc (lit 0x1) (zero child'),
            ('Clone', 'ArchFlow_cloneCall_snapshot', 'initialize:\ncall kZero child 8192',
             'initialize:\ncall kZero child 4096', None, None),
        ):
            with self.subTest(law=law, code=code):
                baseline = check._valid_frame(module)
                for suffix, old, new in (('', code, bad), ('Flow', plan, drift)):
                    if old is None:
                        continue
                    path = check.cwd / (module + suffix + '.form')
                    text = path.read_text()
                    # For the two caller mutations, also poison both preexisting
                    # prefix specifications and their proofs. The independent
                    # ticket check must still detect the drift on JCC_snapshot.
                    count = 5 if suffix and module == 'Clone' else 1
                    self.assertEqual(text.count(old), count, old)
                    path.write_text(text.replace(old, new))
                check._assert_repinned_rejected(baseline, law.encode())


if __name__ == '__main__':
    unittest.main()
