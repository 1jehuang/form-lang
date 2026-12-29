"""Disposable PTY differential (--kernel PATH) and repinned Form controls (--proof)."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pty.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(c) do { if (!(c)) { printf("line %d: %s errno=%d\n", __LINE__, #c, errno); exit(1); } } while (0)
#define IN (EPOLLIN | EPOLLET | EPOLLRDHUP)
#define OUT (EPOLLOUT | EPOLLET)
static void watch(int ep, int op, int fd, unsigned mask, unsigned long tag) {
    struct epoll_event ev = {.events = mask, .data.u64 = tag};
    CHECK(epoll_ctl(ep, op, fd, &ev) == 0);
}
static void expect(int ep, unsigned mask, unsigned long tag, int line) {
    struct epoll_event ev = {0};
    int n = epoll_wait(ep, &ev, 1, mask ? 2000 : 0);
    if (n != !!mask || (n && (ev.data.u64 != tag || ev.events != mask))) {
        printf("line %d: expected %x/%lx got %d %x/%llx\n", line, mask, tag,
               n, ev.events, (unsigned long long)ev.data.u64);
        exit(1);
    }
}
#define QUIET(ep) expect(ep, 0, 0, __LINE__)
#define EDGE(ep, mask, tag) do { expect(ep, mask, tag, __LINE__); QUIET(ep); } while (0)
static int make(void) {
    int ep = epoll_create1(EPOLL_CLOEXEC);
    CHECK(ep >= 0);
    return ep;
}
/* Wait for native flip-buffer delivery without consuming the watch. */
static int queued(int fd, int want) {
    int n;
    for (int i = 0; i < 1000; ++i) {
        CHECK(ioctl(fd, FIONREAD, &n) == 0);
        if (n == want) return 1;
        usleep(1000);
    }
    return 0;
}
static void nonblock(int fd) {
    CHECK(fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK) == 0);
}

/* Form's two byte rings hold precisely 4096 bytes. Linux has a separate
   asynchronous flip buffer, so do not impose this threshold on Linux. */
static void full_ring(int writer, int reader) {
    char data[4096] = {0};
    int w = make(), r = make();
    watch(w, EPOLL_CTL_ADD, writer, OUT, 1);
    watch(r, EPOLL_CTL_ADD, reader, IN, 2);
    EDGE(w, EPOLLOUT, 1);
    CHECK(write(writer, data, sizeof data) == sizeof data);
    EDGE(r, EPOLLIN, 2);
    CHECK(write(writer, data, 1) == -1 && errno == EAGAIN);
    CHECK(syscall(SYS_read, reader, (void *)1, 1) == -1 && errno == EFAULT);
    QUIET(w); QUIET(r);
    CHECK(read(reader, data, 1) == 1);
    EDGE(w, EPOLLOUT, 1); QUIET(r);
    CHECK(write(writer, data, 1) == 1);
    EDGE(r, EPOLLIN, 2); QUIET(w);
    CHECK(tcflush(reader, TCIFLUSH) == 0);
    EDGE(w, EPOLLOUT, 1); QUIET(r);
    CHECK(read(reader, data, 1) == -1 && errno == EAGAIN);
    QUIET(w);
    CHECK(close(w) == 0 && close(r) == 0);
}

int main(int argc, char **argv) {
    int master = make(), slave = make(), tree = make();
    unsigned long token = 0x12345678abcdef00UL;
    char data[32];
    watch(tree, EPOLL_CTL_ADD, slave, EPOLLIN, 3);
    for (int round = 0; round < 2; ++round) {
        int m, s;
        CHECK(openpty(&m, &s, NULL, NULL, NULL) == 0);
        nonblock(m); nonblock(s);
        watch(slave, EPOLL_CTL_ADD, s, round ? IN : (EPOLLET | EPOLLIN), token);
        watch(slave, EPOLL_CTL_MOD, s, IN, token);
        watch(master, EPOLL_CTL_ADD, m, IN, 2);
        QUIET(slave); QUIET(master); QUIET(tree);

        /* Echo is published immediately. Uncommitted text is not. */
        CHECK(write(m, "x", 1) == 1);
        EDGE(master, EPOLLIN, 2);
        CHECK(read(m, data, sizeof data) == 1 && data[0] == 'x');
        QUIET(slave); QUIET(tree);
        CHECK(write(m, "\n", 1) == 1);
        expect(tree, EPOLLIN, 3, __LINE__);
        expect(tree, EPOLLIN, 3, __LINE__);
        struct pollfd probe = {slave, POLLIN, 0};
        CHECK(poll(&probe, 1, 0) == 1 && probe.revents == POLLIN);
        CHECK(syscall(SYS_epoll_wait, slave, (void *)1, 1, 0) == -1 && errno == EFAULT);
        EDGE(slave, EPOLLIN, token); QUIET(tree);
        EDGE(master, EPOLLIN, 2);
        CHECK(read(m, data, sizeof data) == 2);
        CHECK(read(s, data, 1) == 1 && data[0] == 'x');
        QUIET(slave);
        CHECK(write(m, "\004", 1) == 1); /* new EOF while newline is pending */
        EDGE(slave, EPOLLIN, token);
        CHECK(read(s, data, sizeof data) == 1 && data[0] == '\n');
        CHECK(read(s, data, sizeof data) == 0);
        QUIET(slave);

        /* Clearing ICANON exposes a partial line. A second raw write is
           another edge even though no read or wait saw the queue empty. */
        CHECK(write(m, "a", 1) == 1);
        EDGE(master, EPOLLIN, 2);
        CHECK(read(m, data, sizeof data) == 1);
        QUIET(slave);
        struct termios t;
        CHECK(tcgetattr(s, &t) == 0);
        cfmakeraw(&t);
        CHECK(tcsetattr(s, TCSANOW, &t) == 0);
        EDGE(slave, EPOLLIN, token);
        CHECK(write(m, "b", 1) == 1);
        EDGE(slave, EPOLLIN, token);
        CHECK(write(m, "", 0) == 0);
        QUIET(slave); QUIET(master);
        watch(slave, EPOLL_CTL_MOD, s, IN | EPOLLONESHOT, 4);
        EDGE(slave, EPOLLIN, 4);
        CHECK(write(m, "c", 1) == 1 && queued(s, 3));
        QUIET(slave); QUIET(tree);
        watch(slave, EPOLL_CTL_MOD, s, IN | EPOLLONESHOT, 5);
        EDGE(slave, EPOLLIN, 5);
        CHECK(read(s, data, sizeof data) == 3);
        watch(slave, EPOLL_CTL_MOD, s, IN | EPOLLONESHOT, 6);
        QUIET(slave);
        CHECK(write(m, "d", 1) == 1);
        EDGE(slave, EPOLLIN, 6);
        watch(slave, EPOLL_CTL_MOD, s, EPOLLIN, 7);
        expect(slave, EPOLLIN, 7, __LINE__);
        expect(slave, EPOLLIN, 7, __LINE__);
        CHECK(read(s, data, sizeof data) == 1);
        watch(slave, EPOLL_CTL_MOD, s, IN, token);
        QUIET(slave);

        /* A writer gets one initial notification and wakes again after
           positive transfer, partial peer read, drain and IXON restart. */
        t.c_iflag |= IXON;
        CHECK(tcsetattr(s, TCSANOW, &t) == 0);
        int w = make();
        watch(w, EPOLL_CTL_ADD, s, OUT, 8);
        EDGE(w, EPOLLOUT, 8);
        CHECK(write(s, "yz", 2) == 2);
        EDGE(master, EPOLLIN, 2); EDGE(w, EPOLLOUT, 8);
        CHECK(read(m, data, 1) == 1);
        EDGE(w, EPOLLOUT, 8); QUIET(master);
        CHECK(read(m, data, 1) == 1);
        EDGE(w, EPOLLOUT, 8);
        QUIET(slave); QUIET(tree);
        CHECK(write(m, "\023r", 2) == 2 && queued(s, 1));
        EDGE(slave, EPOLLIN, token);
        CHECK(read(s, data, sizeof data) == 1 && data[0] == 'r');
        CHECK(write(s, "!", 1) == -1 && errno == EAGAIN);
        QUIET(w); QUIET(master);
        CHECK(write(m, "\021", 1) == 1);
        EDGE(w, EPOLLOUT, 8); QUIET(slave);
        CHECK(close(w) == 0);
        if (argc > 1) {
            full_ring(m, s); full_ring(s, m);
            QUIET(slave); QUIET(master);
        }

        if (!round) {
            int alias = dup(s);
            int peer = ioctl(m, TIOCGPTPEER, O_RDWR | O_NONBLOCK | O_NOCTTY);
            CHECK(alias >= 0 && peer >= 0 && close(s) == 0 && close(alias) == 0);
            QUIET(master);
            CHECK(write(peer, "q", 1) == 1);
            EDGE(master, EPOLLIN, 2);
            CHECK(close(peer) == 0);
            EDGE(master, EPOLLIN | EPOLLHUP, 2);
            CHECK(read(m, data, 1) == 1 && data[0] == 'q');
            QUIET(master);
            peer = ioctl(m, TIOCGPTPEER, O_RDWR | O_NONBLOCK | O_NOCTTY);
            CHECK(peer >= 0); QUIET(master);
            CHECK(close(peer) == 0);
            EDGE(master, EPOLLHUP, 2);
            CHECK(close(m) == 0);
        } else {
            watch(slave, EPOLL_CTL_MOD, s, IN | EPOLLOUT, 9);
            EDGE(slave, EPOLLOUT, 9);
            CHECK(close(m) == 0);
            EDGE(slave, EPOLLIN | EPOLLOUT | EPOLLHUP | EPOLLERR, 9);
            CHECK(close(s) == 0);
        }
        QUIET(master); QUIET(slave); QUIET(tree);
    }
    puts("pty edges ok");
    return 0;
}
'''


def differential(kernel, backend):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        binary = Path(tmp) / 'pty-edge'
        env = {'PATH': '/usr/bin:/bin', 'TMPDIR': tmp}
        subprocess.run(['cc', '-static', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary, '-lutil'],
                       cwd=tmp, env=env, timeout=30, input=PROBE.encode(), check=True)

        def run(label, args, expected):
            p = subprocess.run(args, cwd=tmp, env=env, stdin=subprocess.DEVNULL,
                               timeout=45, capture_output=True)
            if p.returncode or p.stdout != expected or p.stderr:
                raise AssertionError((label, p.returncode, p.stdout, p.stderr))
            print(label + ': pty edges ok', flush=True)

        ok = b'pty edges ok\n'
        run('Linux', [binary], ok)
        if kernel:
            for cpu in ([backend] if backend else ['kvm', 'tcg']):
                run(cpu, [kernel.resolve(), '--' + cpu, '--report', '--memory', '256',
                          '--wall-ms', '30000', '--elf', '/pty-edge', binary,
                          '--', '/pty-edge', 'profile'],
                    b'Form Kernel: x86_64\n' + ok + b'\nForm Kernel: exit 0x0 \n')


# Paired mutants change the real procedure and its matching flow. Where
# necessary, synchronize generic proof continuations as well. Do not
# change the independent PTY requirements or the approved contract.
CASES = (
    ('ArchFlow_evCtl_setup', 'Event', ('Event', '21 goto slaveArm', '22 goto slaveArm')),
    ('PtyArmChecked', 'Event',
     ('Event', 'slaveArm:\nq = load64 d 8\nq = q + 192', 'slaveArm:\nq = load64 d 8\nq = q + 208'),
     ('EventFlow', '0x15) (tty (lit 0xc0))\n', '0x15) (tty (lit 0xd0))\n'),
     ('PipeWatch', '0x15) (tty (lit 0xc0))', '0x15) (tty (lit 0xd0))')),
    ('PtyScanChecked', 'Event',
     ('Event', 'q = q + 192\ngoto pairEdge', 'q = q + 208\ngoto pairEdge'),
     ('EventFlow', 'pair (plus h (lit 0xc0))', 'pair (plus h (lit 0xd0))')),
    ('PtyScanChecked', 'EventTree',
     ('EventTree', 'q = q + 208', 'q = q + 192'),
     ('LeafLaw', 'pair (plus h (lit 0xd0))', 'pair (plus h (lit 0xc0))', 3)),
    ('PtyConsumeChecked', 'Event', ('Event', 'store64 w wg 40', 'store64 w rg 40'),
     ('EventFlow', 'wg once))', 'rg once))')),
    ('PtyConsumeChecked', 'Event', ('Event', 'mask & 0x40000000', 'mask & 0x20000000'),
     ('EventFlow', 'band mask (lit 0x40000000)', 'band mask (lit 0x20000000)')),
    ('TtyCopyChecked', 'TtyRead', ('TtyRead', 'store64 q x 120', 'store64 q x 112'),
     ('TtyReadFlow', 'write64 q (lit 0x78)', 'write64 q (lit 0x70)')),
    ('TtyPublicationChecked', 'TtyWrite', ('TtyWrite', 'store64 h x 224', 'store64 h x 240'),
     ('TtyWriteFlow', 'write64 h (lit 0xe0)', 'write64 h (lit 0xf0)')),
    ('PtyOutputChecked', 'TtyWrite', ('TtyWrite', 'store64 h c 240', 'store64 h c 224'),
     ('TtyWriteFlow', 'write64 h (lit 0xf0)', 'write64 h (lit 0xe0)')),
    ('PtyOutputChecked', 'TtyWrite',
     ('TtyWrite', 'load64 h 248\nx = x + 1\nstore64 h x 248', 'load64 h 232\nx = x + 1\nstore64 h x 232'),
     ('TtyWriteFlow', 'wake (lit 0xf8)', 'wake (lit 0xe8)')),
    ('ArchFlow_ptyInput', 'TtyWrite', ('TtyWrite', 'x == 0 goto notify', 'x != 0 goto notify')),
    ('PtyHangupChecked', 'TtyState', ('TtyState', 'x != 0 goto done\n# HUP', 'x != 1 goto done\n# HUP'),
     ('TtyStateFlow', 'eq (sat x5 (lit 0x1)) (lit 0x0)', 'eq (sat x5 (lit 0x1)) (lit 0x1)')),
    ('PtyHangupChecked', 'TtyState',
     ('TtyState', 'load64 h 224\nx = x + 1\nstore64 h x 224', 'load64 h 240\nx = x + 1\nstore64 h x 240'),
     ('TtyStateFlow', 'wake h2 (lit 0xe0)', 'wake h2 (lit 0xf0)')),
    ('TtyAccessChecked', 'TtySettings',
     ('TtySettings', 'load64 h 224\nv = v + 1\nstore64 h v 224', 'load64 h 240\nv = v + 1\nstore64 h v 240'),
     ('TtySettingsFlow', 'wake (lit 0xe0)', 'wake (lit 0xf0)')),
    ('ArchFlow_ptyFlush', 'TtySettings', ('TtySettings', 'store64 h e 248', 'store64 h e 232')),
)


def proof(form):
    for name in ('EventPtyLaw', 'PipeWatch', 'TtyReadLaw', 'TtyWriteLaw', 'TtyStateLaw', 'TtySettingsLaw'):
        subprocess.run([form, '--check', name + '.form'], cwd=HERE,
                       check=True, stdout=subprocess.DEVNULL, timeout=120)
    for declaration, module, *changes in CASES:
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for src in HERE.glob('*.form'):
                shutil.copyfile(src, root / src.name)
            profile = root / 'Architecture.form'
            approved, = re.findall(r'^contract ([0-9a-f]{64})\n\Z', profile.read_text(), re.M)
            modules = re.findall(r'^module (\w+) ', profile.read_text(), re.M)
            suffix = ':' + approved + ' ' + ' '.join(modules)
            for name, old, new, *count in changes:
                target = root / (name + '.form')
                text = target.read_text()
                if text.count(old) != (count or [1])[0]:
                    raise AssertionError((name, old))
                target.write_text(text.replace(old, new))

            def refuse(name):
                request = '2:' + hashlib.sha256(profile.read_bytes()).hexdigest() + suffix
                frame = root / 'frame'
                p = subprocess.run([form, '--proof-frame', '--architecture', request,
                                    name + '.form', frame], cwd=root, capture_output=True, timeout=180)
                if p.returncode != 1 or frame.exists():
                    raise AssertionError((declaration, name, p.returncode, p.stderr))
                return p.stderr

            # EventTree imports EventFlow and owns the cross-module laws.
            owner = 'EventTree' if module == 'Event' and len(changes) > 1 else module
            for name in dict.fromkeys((module, owner)):
                error = refuse(name)
                stale = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                     error)
                if not stale:
                    raise AssertionError((name, error))
                prefix = 'module ' + name + ' '
                text, matched = re.subn('^' + prefix + '[0-9a-f]{64}$', prefix + stale[1].decode(),
                                        profile.read_text(), flags=re.M)
                if matched != 1:
                    raise AssertionError(name)
                profile.write_text(text)
            error = refuse(owner)
            if error != f'declaration {declaration} failed type checking\n'.encode():
                raise AssertionError((declaration, error))
            print(f'{module}: repinned mutation rejected by {declaration}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path)
    parser.add_argument('--backend', choices=['kvm', 'tcg'])
    parser.add_argument('--proof', action='store_true', help='check Form roots and rejection controls only')
    parser.add_argument('--form', type=Path, default=HERE.parents[1] / 'form')
    args = parser.parse_args()
    if args.proof:
        proof(args.form.resolve())
    else:
        differential(args.kernel, args.backend)


if __name__ == '__main__':
    main()
