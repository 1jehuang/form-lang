"""Linux pidfd edge control and optional Form Kernel differential."""
import argparse
import hashlib
import re
import shutil
from pathlib import Path
import subprocess
import tempfile

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/epoll.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define PIDFD_NONBLOCK O_NONBLOCK
#define CHECK(x) do { if (!(x)) { printf("failed: %s errno=%d\n", #x, errno); return 1; } } while (0)
static int quiet(int ep) {
    struct epoll_event ev;
    return epoll_wait(ep, &ev, 1, 0) == 0;
}
static int edge(int ep, unsigned tag, int timeout, int reaped) {
    struct epoll_event ev;
    return epoll_wait(ep, &ev, 1, timeout) == 1 && ev.data.u64 == tag &&
           (ev.events == EPOLLIN || (reaped && ev.events == (EPOLLIN | EPOLLHUP)));
}
int main(void) {
    int gate[2], status;
    CHECK(pipe(gate) == 0);
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        char c;
        close(gate[1]);
        _exit(read(gate[0], &c, 1) == 0 ? 37 : 38);
    }
    CHECK(close(gate[0]) == 0);
    int pidfd = syscall(SYS_pidfd_open, child, PIDFD_NONBLOCK);
    CHECK(pidfd >= 0);
    int inner = epoll_create1(0), outer = epoll_create1(0);
    CHECK(inner >= 0 && outer >= 0);
    struct epoll_event leaf = {.events=EPOLLIN | EPOLLET, .data.u64=11};
    struct epoll_event tree = {.events=EPOLLIN, .data.u64=22};
    CHECK(epoll_ctl(inner, EPOLL_CTL_ADD, pidfd, &leaf) == 0);
    CHECK(epoll_ctl(outer, EPOLL_CTL_ADD, inner, &tree) == 0);
    CHECK(quiet(outer) && quiet(inner));
    CHECK(close(gate[1]) == 0);
    CHECK(edge(outer, 22, 3000, 0));
    CHECK(edge(inner, 11, 0, 0));
    CHECK(quiet(inner) && quiet(outer));
    leaf.data.u64 = 33;
    CHECK(epoll_ctl(inner, EPOLL_CTL_MOD, pidfd, &leaf) == 0);
    CHECK(edge(outer, 22, 0, 0));
    CHECK(edge(inner, 33, 0, 0));
    CHECK(quiet(inner) && quiet(outer));
    CHECK(waitpid(child, &status, 0) == child);
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 37);
    leaf.data.u64 = 44;
    CHECK(epoll_ctl(inner, EPOLL_CTL_MOD, pidfd, &leaf) == 0);
    CHECK(edge(inner, 44, 0, 1));
    CHECK(quiet(inner) && quiet(outer));
    CHECK(close(pidfd) == 0 && close(inner) == 0 && close(outer) == 0);
    puts("pidfd edge ok");
    return 0;
}
'''


def proof(form):
    source = Path(__file__).resolve().parent
    cases = (
        ('PidArmChecked', 'Event', 'store64 w 0 32', 'store64 w 1 32',
         'EventFlow', 'write64 w (lit 0x20) z', 'write64 w (lit 0x20) (lit 0x1)'),
        ('PidScanChecked', 'Event', 'rg = bits', 'rg = 0',
         'EventFlow', 'compare bits z', 'compare z z'),
        ('PidLeafChecked', 'EventTree', 'rg = bits', 'rg = 0',
         'LeafLaw', 'compare bits z', 'compare z z'),
    )
    for root in ('PipeWatch', 'LeafLaw'):
        subprocess.run([form, '--check', root + '.form'], cwd=source, check=True,
                       stdout=subprocess.DEVNULL, timeout=120)
    for law, module, old, new, flow, plan, changed in cases:
        with tempfile.TemporaryDirectory() as tmp:
            cwd = Path(tmp)
            for path in source.glob('*.form'):
                shutil.copyfile(path, cwd / path.name)
            profile = cwd / 'Architecture.form'
            pin, = re.findall(r'^string modules "2:([0-9a-f]{64} .+)"$',
                              (cwd / 'Build.form').read_text(), re.M)
            digest, modules = pin.split(' ', 1)
            if digest != hashlib.sha256(profile.read_bytes()).hexdigest():
                raise AssertionError('stale architecture')
            edits = [(module, old, new, 1), (flow, plan, changed, 1)]
            if law == 'PidArmChecked':
                # Match the generic registration proof's local expansion too.
                edits.append(('PipeWatch', 'let pid := store w (lit 0x20) z',
                              'let pid := store w (lit 0x20) (lit 0x1)', 1))
            if flow == 'LeafLaw':
                # Keep the generic step statement and proof aligned with JEWl.
                edits.append((flow, 'compare b z', 'compare z z', 2))
            for name, before, after, count in edits:
                path = cwd / (name + '.form')
                text = path.read_text()
                if text.count(before) != count:
                    raise AssertionError((name, before))
                path.write_text(text.replace(before, after))

            frame = cwd / 'frame'
            def reject(root):
                request = '2:' + hashlib.sha256(profile.read_bytes()).hexdigest() + ' ' + modules
                result = subprocess.run([form, '--proof-frame', '--architecture', request,
                                         root + '.form', frame], cwd=cwd, capture_output=True, timeout=120)
                if result.returncode != 1 or frame.exists():
                    raise AssertionError((law, result.returncode, result.stderr))
                return result.stderr

            # EventTree owns all three laws and imports EventFlow through PipeWatch.
            for root in dict.fromkeys((module, 'EventTree')):
                error = reject(root)
                match = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', error)
                if not match:
                    raise AssertionError((root, error))
                prefix = 'module ' + root + ' '
                updated, count = re.subn('^' + prefix + '[0-9a-f]{64}$', prefix + match[1].decode(),
                                         profile.read_text(), flags=re.M)
                if count != 1:
                    raise AssertionError(root)
                profile.write_text(updated)
            error = reject('EventTree')
            if error != f'declaration {law} failed type checking\n'.encode():
                raise AssertionError((law, error))
            print(f'{law}: repinned mutation rejected')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path)
    parser.add_argument('--proof', action='store_true', help='run Form regressions only')
    parser.add_argument('--form', type=Path, default=Path(__file__).resolve().parents[2] / 'form')
    args = parser.parse_args()
    if args.proof:
        return proof(args.form.resolve())
    marker = b'pidfd edge ok\n'
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'pid-edge'
        subprocess.run(['cc', '-static', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True)

        def run(label, command, expected):
            result = subprocess.run(command, cwd=tmp, stdin=subprocess.DEVNULL,
                                    capture_output=True, timeout=45)
            if result.returncode or result.stdout != expected:
                raise SystemExit(f'{label}: exit {result.returncode}, '
                                 f'stdout={result.stdout!r}, stderr={result.stderr!r}')
            print(f'{label}: pidfd edge ok')

        run('Linux', [binary], marker)
        if args.kernel:
            for backend in ('--kvm', '--tcg'):
                run(backend, [args.kernel.resolve(), backend, '--report', '--memory', '256',
                              '--elf', '/pid-edge', binary, '--', '/pid-edge'],
                    b'Form Kernel: x86_64\n' + marker + b'\nForm Kernel: exit 0x0 \n')


if __name__ == '__main__':
    main()
