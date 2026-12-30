"""Compare Linux open-file-description and POSIX record lock ownership."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("line %d: %s errno %d\n", __LINE__, #x, errno); return 1; } } while (0)
static struct flock answer;

static int lock(int fd, int cmd, short type, off_t start, off_t len, pid_t pid) {
    answer = (struct flock){.l_type = type, .l_whence = SEEK_SET, .l_start = start,
                            .l_len = len, .l_pid = pid};
    int rc = fcntl(fd, cmd, &answer);
    return rc == -1 ? errno : rc == 0 ? 0 : -1;
}

/* Ask about a write. Only l_type is significant if there is no conflict. */
static int sees(int fd, int cmd, off_t start, off_t len, short type, pid_t pid) {
    return !lock(fd, cmd, F_WRLCK, start, len, 0) && answer.l_type == type &&
           (type == F_UNLCK || (answer.l_pid == pid && answer.l_whence == SEEK_SET &&
                                answer.l_start == start && answer.l_len == len));
}

static volatile sig_atomic_t caught;
static void alarm_handler(int sig) { caught = sig; }

/* A distinct description in the same task is a real contender. The
   interrupt must not convert the request to a grant or drop the owner. */
static int interrupt_wait(int fd, int peer) {
    struct sigaction action = {.sa_handler = alarm_handler}, old;
    struct itimerval timer = {.it_value = {.tv_usec = 100000}, .it_interval = {.tv_usec = 100000}};
    struct itimerval stop = {0};
    CHECK(!sigemptyset(&action.sa_mask) && !sigaction(SIGALRM, &action, &old));
    CHECK(!setitimer(ITIMER_REAL, &timer, NULL));
    int err = lock(peer, F_OFD_SETLKW, F_WRLCK, 0, 0, 0);
    CHECK(!setitimer(ITIMER_REAL, &stop, NULL) && !sigaction(SIGALRM, &old, NULL));
    CHECK(err == EINTR && caught == SIGALRM);
    CHECK(sees(peer, F_OFD_GETLK, 0, 0, F_WRLCK, -1));
    CHECK(sees(fd, F_OFD_GETLK, 0, 0, F_UNLCK, 0));
    return 0;
}

/* With no installed fd, the queued file still owns its byte range. A
   read without control data and receiver shutdown both drop that last ref.
   Neither is a process close of the file carrying our separate POSIX lock. */
static int queued(const char *path, int peer, int how) {
    int sv[2], fd = open(path, O_RDWR);
    CHECK(fd >= 0 && !socketpair(AF_UNIX, SOCK_STREAM, 0, sv));
    CHECK(!lock(fd, F_OFD_SETLK, F_WRLCK, 2, 4, 0));
    CHECK(!flock(fd, LOCK_SH) && !flock(fd, LOCK_EX | LOCK_NB) && !flock(fd, LOCK_UN));
    CHECK(sees(peer, F_GETLK, 2, 4, F_WRLCK, -1));
    char tag = 'q';
    struct iovec iov = {&tag, 1};
    union { struct cmsghdr header; char bytes[CMSG_SPACE(sizeof fd)]; } c = {0};
    struct msghdr msg = {.msg_iov = &iov, .msg_iovlen = 1,
                         .msg_control = &c, .msg_controllen = sizeof c};
    c.header.cmsg_len = CMSG_LEN(sizeof fd);
    c.header.cmsg_level = SOL_SOCKET;
    c.header.cmsg_type = SCM_RIGHTS;
    memcpy(CMSG_DATA(&c.header), &fd, sizeof fd);
    CHECK(sendmsg(sv[0], &msg, 0) == 1 && !close(fd));
    CHECK(sees(peer, F_OFD_GETLK, 2, 4, F_WRLCK, -1));
    CHECK(!lock(peer, F_SETLK, F_WRLCK, 16, 1, 0));
    tag = 0;
    if (how == 0) {
        memset(&c, 0, sizeof c);
        CHECK(recvmsg(sv[1], &msg, 0) == 1 && tag == 'q' && !(msg.msg_flags & MSG_CTRUNC));
        CHECK(msg.msg_controllen == sizeof c && c.header.cmsg_level == SOL_SOCKET);
        CHECK(c.header.cmsg_type == SCM_RIGHTS && c.header.cmsg_len == CMSG_LEN(sizeof fd));
        memcpy(&fd, CMSG_DATA(&c.header), sizeof fd);
        CHECK(sees(fd, F_OFD_GETLK, 2, 4, F_UNLCK, 0));
        CHECK(sees(peer, F_GETLK, 2, 4, F_WRLCK, -1));
        CHECK(sees(fd, F_OFD_GETLK, 16, 1, F_WRLCK, getpid()));
        CHECK(!close(fd));
    } else if (how == 1) {
        CHECK(read(sv[1], &tag, 1) == 1 && tag == 'q');
        CHECK(sees(peer, F_GETLK, 2, 4, F_UNLCK, 0));
    }
    CHECK(!close(sv[1]) && !close(sv[0]));
    CHECK(sees(peer, F_OFD_GETLK, 2, 4, F_UNLCK, 0));
    CHECK(sees(peer, F_OFD_GETLK, 16, 1, how ? F_WRLCK : F_UNLCK, getpid()));
    CHECK(!lock(peer, F_SETLK, F_UNLCK, 16, 1, 0));
    return 0;
}

int main(int argc, char **argv) {
    (void)argv;
    setbuf(stdout, NULL);
    /* Native memfd, then the same named-file setup used in guest RAM. */
    char path[64] = "db.lock";
    int peer = argc == 1 ? memfd_create("db.lock", 0) : open(path, O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(peer >= 0);
    if (argc == 1) snprintf(path, sizeof path, "/proc/self/fd/%d", peer);
    int fd = open(path, O_RDWR), alias = dup(fd), spare = open(path, O_RDWR);
    CHECK(fd >= 0 && alias >= 0 && spare >= 0);

    /* An independent open is the same POSIX owner, but a different OFD. */
    int wait = lock(fd, F_SETLKW, F_WRLCK, 0, 0, 17);
    int get = lock(peer, F_GETLK, F_WRLCK, 0, 0, 17);
    int self = answer.l_type;
    int set = lock(peer, F_SETLK, F_UNLCK, 0, 0, 17);
    printf("POSIX SETLKW=%d GETLK=%d SETLK=%d\n", wait, get, set);
    CHECK(!wait && !get && !set && self == F_UNLCK);
    /* Observe SETLKW's whole-file grant before SETLK can mask a no-op. */
    wait = lock(fd, F_OFD_SETLKW, F_WRLCK, 0, 0, 0);
    get = lock(peer, F_OFD_GETLK, F_RDLCK, 3, 1, 0);
    int held = answer.l_type == F_WRLCK && answer.l_pid == -1 &&
               answer.l_whence == SEEK_SET && !answer.l_start && !answer.l_len;
    set = lock(alias, F_OFD_SETLK, F_WRLCK, 0, 0, 0);
    printf("OFD SETLKW=%d GETLK=%d SETLK=%d\n", wait, get, set);
    CHECK(!wait && !get && !set && held);
    CHECK(sees(alias, F_OFD_GETLK, 0, 0, F_UNLCK, 0));
    CHECK(lock(peer, F_OFD_GETLK, F_WRLCK, 0, 0, -1) == EINVAL);
    CHECK(lock(fd, F_OFD_SETLK, F_UNLCK, 0, 0, 1) == EINVAL);
    CHECK(lock(alias, F_OFD_SETLKW, F_UNLCK, 0, 0, -1) == EINVAL);
    CHECK(!close(spare));
    CHECK(sees(peer, F_OFD_GETLK, 0, 0, F_WRLCK, -1));
    CHECK(sees(fd, F_GETLK, 0, 0, F_WRLCK, -1));
    CHECK(lock(peer, F_OFD_SETLK, F_RDLCK, 0, 0, 0) == EAGAIN);
    CHECK(lock(fd, F_SETLK, F_RDLCK, 0, 0, 0) == EAGAIN);

    CHECK(!interrupt_wait(fd, peer));

    /* Leave [0,8) OFD-locked and take an adjacent POSIX lock. */
    pid_t parent = getpid();
    CHECK(!lock(alias, F_OFD_SETLK, F_UNLCK, 8, 0, 0));
    CHECK(!lock(peer, F_SETLK, F_WRLCK, 8, 4, 0));
    CHECK(sees(fd, F_GETLK, 8, 4, F_UNLCK, 0));
    CHECK(sees(fd, F_OFD_GETLK, 8, 4, F_WRLCK, parent));
    CHECK(lock(fd, F_OFD_SETLK, F_RDLCK, 8, 4, 0) == EAGAIN);
    int status;
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        CHECK(sees(fd, F_GETLK, 8, 4, F_WRLCK, parent));
        CHECK(lock(peer, F_SETLK, F_WRLCK, 8, 4, 0) == EAGAIN);
        CHECK(sees(alias, F_OFD_GETLK, 0, 8, F_UNLCK, 0));
        CHECK(!lock(fd, F_OFD_SETLK, F_RDLCK, 0, 8, 0));
        _exit(0);
    }
    CHECK(waitpid(child, &status, 0) == child && !status);
    CHECK(sees(peer, F_OFD_GETLK, 0, 8, F_RDLCK, -1));
    CHECK(sees(fd, F_OFD_GETLK, 8, 4, F_WRLCK, parent));
    CHECK(!lock(peer, F_SETLK, F_RDLCK, 0, 8, 0));
    CHECK(!lock(peer, F_OFD_SETLK, F_RDLCK, 0, 8, 0));
    CHECK(!lock(peer, F_OFD_SETLK, F_UNLCK, 0, 8, 0));

    /* Any close drops our POSIX locks. Only the final alias drops the OFD. */
    CHECK(!close(fd));
    CHECK(sees(peer, F_OFD_GETLK, 8, 4, F_UNLCK, 0));
    int reused = open(path, O_RDWR);
    CHECK(reused == fd && sees(reused, F_OFD_GETLK, 0, 8, F_RDLCK, -1));
    CHECK(lock(reused, F_OFD_SETLK, F_WRLCK, 0, 0, 0) == EAGAIN);
    CHECK(!close(alias) && sees(peer, F_OFD_GETLK, 0, 0, F_UNLCK, 0));
    CHECK(!lock(reused, F_OFD_SETLK, F_WRLCK, 0, 0, 0));
    CHECK(sees(peer, F_GETLK, 0, 0, F_WRLCK, -1));
    CHECK(!close(reused) && sees(peer, F_GETLK, 0, 0, F_UNLCK, 0));
    for (int how = 0; how < 3; ++how) CHECK(!queued(path, peer, how));
    CHECK(!close(peer));
    puts("ofd ownership ok");
    return 0;
}
'''


class OfdLocks(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        cwd = Path(tmp.name).resolve()
        binary = cwd / 'ofd-locks'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=cwd, check=True, timeout=30)

        def probe(*args):
            run = subprocess.run([binary, *args], cwd=cwd, capture_output=True, timeout=10)
            self.assertEqual((run.returncode, run.stderr), (0, b''), run.stdout)
            self.assertTrue(run.stdout.endswith(b'ofd ownership ok\n'), run.stdout)
            return run.stdout

        native = probe()
        self.assertEqual(probe('named'), native)
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        expected = b'Form Kernel: x86_64\n' + native + b'\nForm Kernel: exit 0x0 \n'
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                run = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/ofd-locks', binary, '--', '/ofd-locks', 'named'],
                                     cwd=binary.parent, stdin=subprocess.DEVNULL,
                                     capture_output=True, timeout=45)
                self.assertEqual(run.stdout.decode('ascii'), expected.decode('ascii'), run.stderr)
                self.assertEqual((run.returncode, run.stderr), (0, b''))


if __name__ == '__main__':
    unittest.main()
