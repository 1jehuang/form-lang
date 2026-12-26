"""Real KVM regression for two private durable volumes on --pair.

Run: /usr/bin/python3 -IBS test_bank_volume.py PATH/TO/form-kernel
Synthetic data only. Each bank receives its own script on its own stdin.
Lock release after a kill is observed, not bounded: a replacement must wait.
"""
import fcntl
import os
from pathlib import Path
import re
import signal
import struct
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive
from test_bank_io import WALL_MS, TIMEOUT, check, python_image

HERE = Path(__file__).resolve().parent
MAGIC = int(re.search(r'const volMagic (\w+)', (HERE.parent / 'Vault.form').read_text())[1], 0)
GUEST = 'import os;exec(eval(os.read(0,4096)))'
SAVE = """
f = os.open('/persist/who', os.O_CREAT | os.O_WRONLY | os.O_TRUNC, 0o600)
os.write(f, {0!r}); os.fsync(f); os.close(f)
f = os.open('/persist/big', os.O_CREAT | os.O_WRONLY | os.O_TRUNC, 0o600)
for i in range(40): os.write(f, {0!r} * 4096)
os.fsync(f); os.close(f)
os.write(1, b'saved')
"""
LOAD = """
who = open('/persist/who', 'rb', 0).read(100)
big = open('/persist/big', 'rb', 0).read()
os.write(1, who + b' ' + str(big == who * 163840).encode())
"""
APPEND = """
f = os.open('/persist/log', os.O_CREAT | os.O_WRONLY | os.O_APPEND, 0o600)
for i in range(100000):
    os.write(f, b'%d\\n' % i); os.fsync(f); os.write(1, b'%d\\n' % i)
"""
TAIL = "os.write(1, open('/persist/log', 'rb', 0).read().splitlines()[-1])"
IDLE = 'os.read(0, 1)'


def start(kernel, dirs):
    flags = [x for d in dirs for x in ('--volume', d)]
    return Pair(kernel, ['--memory', 256, '--wall-ms', WALL_MS, *flags, *python_image(), GUEST])


def feed(pair, scripts):
    for end, text in zip((pair.a, pair.b), scripts):
        data = repr(text).encode()
        check(len(data) <= 4096, 'long guest script')
        try:
            end.stdin.write(data)
        except BrokenPipeError:
            pass


def rest(fd):
    data = b''
    while part := receive(fd, 65536, TIMEOUT):
        data += part
    return data


def run(kernel, dirs, a, b):
    with start(kernel, dirs) as pair:
        feed(pair, (a, b))
        return pair.wait(TIMEOUT), rest(pair.a.stdout), rest(pair.b.stdout)


def settle(*dirs):
    end = time.monotonic() + 10
    for path in dirs:
        fd = os.open(path, os.O_RDONLY)
        try:
            while True:
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    check(time.monotonic() < end, 'volume lock leaked')
                    time.sleep(.002)
        finally:
            os.close(fd)


def main(kernel):
    with tempfile.TemporaryDirectory() as tmp:
        top = Path(tmp)

        def private(name):
            path = top / name
            path.mkdir(mode=0o700)
            return path

        a, b, c = map(private, 'abc')
        secrets = b'AAAA', b'BBBB'
        check(run(kernel, [a, b], *map(SAVE.format, secrets)) == (0, b'saved', b'saved'), 'save')
        good = 0, b'AAAA True', b'BBBB True'
        check(run(kernel, [a, b], LOAD, LOAD) == good, 'reopen')
        check(run(kernel, [b, a], LOAD, LOAD) == (0, good[2], good[1]), 'directory selects contents')
        images = [(d / 'form.volume').read_bytes() for d in (a, b)]
        for own, image in enumerate(images):
            check(secrets[own] in image and secrets[1 - own] not in image, 'peer bytes in volume')
        print('PASS: save, reopen, swap and peer-byte scan', flush=True)

        def refused(dirs, why):
            # Exit 1 is also A's failure bit. The launcher's own diagnostic
            # and silence from both banks distinguish a refusal before boot.
            with start(kernel, dirs) as pair:
                feed(pair, (LOAD, LOAD))
                code = pair.wait(TIMEOUT)
                guest = b''.join(rest(s) for e in (pair.a, pair.b) for s in (e.stdout, e.stderr))
                log = rest(pair.log)
            check(code != 0 and not guest and log.startswith(b'form-kernel: invalid '),
                  f'{why}: {code} {guest} {log}')

        os.symlink(a, top / 'alias')
        refused([a], 'one volume')
        refused([a, b, c], 'three volumes')
        for same in (a, f'{a}/.', top / 'alias'):
            refused([a, same], 'one directory twice')
        refused([a, top / 'none'], 'missing')
        os.chmod(c, 0o755)
        refused([a, c], 'public directory')
        os.chmod(c, 0o700)
        with start(kernel, [a, b]) as holder:
            feed(holder, (f"os.write(1, b'up');{IDLE}",) * 2)
            for end in (holder.a, holder.b):
                check(receive(end.stdout, 2, TIMEOUT) == b'up', 'holder')
            refused([a, c], 'first held')
            refused([c, b], 'second held')
            os.kill(holder.pid, signal.SIGKILL)
            holder.wait()
        settle(a, b)
        check(run(kernel, [a, b], LOAD, LOAD) == good, 'refusals preserve both volumes')
        print('PASS: incomplete, shared, public, missing and held volumes', flush=True)

        # Only a zero exit commits without fsync. A failed commit is exit 126.
        lazy = "f = os.open('/persist/who', os.O_CREAT | os.O_WRONLY | os.O_TRUNC, 0o600);os.write(f, {0!r});"
        show = "os.write(1, open('/persist/who', 'rb', 0).read() if os.path.exists('/persist/who') else b'none')"
        for own in range(2):
            dirs = [private(f'exit{own}{i}') for i in range(2)]
            scripts = [lazy.format(s) for s in secrets]
            scripts[own] += 'os._exit(3)'
            want = [*secrets]
            want[own] = b'none'
            check(run(kernel, dirs, *scripts) == (1 << own, b'', b''), 'nonzero exit')
            check(run(kernel, dirs, show, show) == (0, *want), 'exit commit')
            with start(kernel, dirs) as pair:
                feed(pair, [lazy.format(b'NEW' + s) + f"os.write(1, b'up');{IDLE}" for s in secrets])
                ends = pair.a, pair.b
                for end in ends:
                    check(receive(end.stdout, 2, TIMEOUT) == b'up', 'commit start')
                os.chmod(dirs[own], 0o500)
                for end in ends:
                    end.stdin.write(b'x')
                check(pair.wait(TIMEOUT) == 1 << own, 'failed exit commit')
                logs = [rest(end.stderr) for end in ends]
            os.chmod(dirs[own], 0o700)
            want = [b'NEW' + s for s in secrets]
            want[own] = b'none'
            check(run(kernel, dirs, show, show) == (0, *want), f'peer of a failed commit {logs}')
        print('PASS: exit commits, skips and fails for its owner alone', flush=True)

        # A valid host container whose body the guest must refuse.
        bad = []
        for name in ('bad1', 'bad2'):
            path, body, h = private(name), b'not a volume' * 20, 1
            for byte in body:
                h = (h * 65599 + byte) & 0xffffffff
            (path / 'form.volume').write_bytes(struct.pack('<QQQ', MAGIC, len(body), h) + body)
            os.chmod(path / 'form.volume', 0o600)
            bad.append((path, (path / 'form.volume').read_bytes()))
        x, y = bad[0][0], bad[1][0]
        ran = "os.write(1, b'RAN')"
        check(run(kernel, [x, b], ran, LOAD) == (1, b'', good[2]), 'A corrupt')
        check(run(kernel, [a, y], LOAD, ran) == (2, good[1], b''), 'B corrupt')
        check(run(kernel, [x, y], ran, ran) == (3, b'', b''), 'both corrupt')
        for path, before in bad:
            check((path / 'form.volume').read_bytes() == before, 'corrupt volume overwritten')
        print('PASS: a corrupt volume retires only its owner', flush=True)

        with start(kernel, [a, b]) as pair:
            feed(pair, (APPEND, APPEND))
            seen = []
            for end in (pair.a, pair.b):
                data = b''
                while data.count(b'\n') < 20:
                    data += receive(end.stdout, 1, TIMEOUT)
                seen.append(int(data.splitlines()[-1]))
            os.kill(pair.pid, signal.SIGKILL)
            pair.wait()
        settle(a, b)
        code, *last = run(kernel, [a, b], TAIL, TAIL)
        check(code == 0 and all(int(got) >= want for got, want in zip(last, seen)), 'acknowledged data lost')
        check(run(kernel, [a, b], LOAD, LOAD) == good, 'older data lost')
        print('PASS: acknowledged writes survive SIGKILL', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: /usr/bin/python3 -IBS test_bank_volume.py PATH/TO/form-kernel')
    main(Path(sys.argv[1]).resolve(strict=True))
