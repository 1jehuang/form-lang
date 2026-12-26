"""Real KVM regression: one bank ends, its volume reopens, the peer lives on.

Run: /usr/bin/python3 -IBS test_bank_reopen.py PATH/TO/form-kernel
Synthetic data only. Recovery is a NEW launch on the released directory. The
old launch never revives a retired bank. Release time is observed, not bounded.
"""
import fcntl
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import receive
from test_bank_io import TIMEOUT, check
from test_bank_volume import feed, run, settle, start

SAVE = """
f = os.open('/persist/who', os.O_CREAT | os.O_WRONLY | os.O_TRUNC, 0o600)
os.write(f, {0!r}); os.fsync(f); os.close(f)
"""
SHOW = "os.write(1, open('/persist/who', 'rb', 0).read())"
# The peer answers a byte at a time and rewrites its own file on each one.
SERVE = """
n = 0
os.write(1, b'up')
while c := os.read(0, 1):
    n += 1
    f = os.open('/persist/who', os.O_CREAT | os.O_WRONLY | os.O_TRUNC, 0o600)
    os.write(f, b'peer%d' % n); os.fsync(f); os.close(f)
    os.write(1, c)
"""


def held(path):
    fd = os.open(path, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return False
    except BlockingIOError:
        return True
    finally:
        os.close(fd)


def ping(end, byte):
    end.stdin.write(byte)
    check(receive(end.stdout, 1, TIMEOUT) == byte, 'peer stopped serving')


def exercise(kernel, top, own, code):
    """Bank `own` ends with `code`. Its peer must not notice."""
    name = f'{own}{code}'
    dirs = [top / f'{name}-{x}' for x in 'ab']
    spare = top / f'{name}-spare'
    for path in (*dirs, spare):
        path.mkdir(mode=0o700)
    mine, other = dirs[own], dirs[1 - own]
    script = [SERVE, SERVE]
    script[own] = SAVE.format(b'first') + "os.write(1, b'up'); os.read(0, 1); os._exit(%d)" % code
    with start(kernel, dirs) as old:
        ends = old.a, old.b
        feed(old, script)
        for end in ends:
            check(receive(end.stdout, 2, TIMEOUT) == b'up', 'boot')
        check(held(mine) and held(other), 'both volumes start locked')
        ping(ends[1 - own], b'1')
        ends[own].stdin.write(b'x')
        settle(mine)
        check(held(other), 'peer volume was released too')
        ping(ends[1 - own], b'2')

        # A new launch owns the released directory while the old one still runs.
        good = run(kernel, [mine, spare], SHOW + SAVE.format(b'second'), 'pass')
        check(good == (0, b'first', b''), f'reopen beside a live peer: {good}')
        settle(mine)
        image = (mine / 'form.volume').read_bytes()
        ping(ends[1 - own], b'3')
        check(held(other), 'peer lost its lock')
        ends[1 - own].stdin.close()
        want = 1 << own if code else 0
        got = old.wait(TIMEOUT)
        check(got == want, f'old launch status {got}, not {want}')
    settle(*dirs)
    check((mine / 'form.volume').read_bytes() == image, 'old launch wrote after release')
    good = run(kernel, dirs, SHOW, SHOW)
    seen = [b'peer3', b'peer3']
    seen[own] = b'second'
    check(good == (0, *seen), f'both homes after the old launch: {good}')
    print(f'PASS: bank {"AB"[own]} exit {code}, reopened beside its live peer', flush=True)


def main(kernel):
    with tempfile.TemporaryDirectory() as tmp:
        for own in 0, 1:
            for code in 0, 7:
                exercise(kernel, Path(tmp), own, code)


if __name__ == '__main__':
    main(sys.argv[1])
