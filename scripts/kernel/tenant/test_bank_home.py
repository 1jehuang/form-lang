"""Real Jcode workers whose files outlive the kernel that wrote them.

Each bank owns one host directory. Files are written with the worker's own
tools, then read by new workers after a clean end and after SIGKILL. This is
whole-pair replacement. test_bank_reopen.py reopens one bank beside its peer.
"""

import os
from pathlib import Path
import signal
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive
from test_bank_volume import settle
from test_bank_worker import contract, program


def exercise(launcher, portable, suite):
    with tempfile.TemporaryDirectory() as tmp, program(portable) as args:
        dirs = [Path(tmp) / name for name in 'ab']
        for path in dirs:
            path.mkdir(mode=0o700)
        values = [''.join(os.urandom(64).hex() + '\n' for _ in range(64)) for _ in dirs]
        base = ['--elf', '/usr/bin/sync', '/usr/bin/sync', *args]

        def workers(pair):
            both = [suite.Worker(end, timeout=30) for end in (pair.a, pair.b)]
            for w in both:
                w.probe()
            return both

        def start(order):
            return Pair(launcher, [x for d in order for x in ('--volume', d)] + base)

        def finish(pair):
            for end in pair.a, pair.b:
                end.stdin.close()
            assert pair.wait(30) == 0, 'worker exit or final commit failed'
            assert not receive(pair.log, 1, 1), 'launcher diagnostic'

        with start(dirs) as pair:
            for w, value in zip(workers(pair), values):
                w.call('write', file_path='/persist/project/notes.txt', content=value)
            finish(pair)
        settle(*dirs)
        print('PASS: worker files committed at a clean end', flush=True)

        with start(dirs) as pair:
            for own, (w, value) in enumerate(zip(workers(pair), values)):
                w.read('/persist/project/notes.txt', value)
                w.call('bash', command=f'printf "acked-{own}\\n" >/persist/project/log && sync /persist/project/log')
                # The write tool syncs before it replies. A shell redirect does not.
                w.call('write', file_path='/persist/project/tool.txt', content=f'tool-{own}\n')
                w.call('bash', command='printf lost >/persist/project/late.txt')
            os.kill(pair.pid, signal.SIGKILL)
            pair.wait()
        settle(*dirs)

        # The host directory alone selects the contents, so swap them.
        with start(dirs[::-1]) as pair:
            for w, own in zip(workers(pair), (1, 0)):
                w.read('/persist/project/notes.txt', values[own])
                w.read('/persist/project/log', f'acked-{own}\n')
                w.read('/persist/project/tool.txt', f'tool-{own}\n')
                seen = w.call('bash', command='test ! -e /persist/project/late.txt && printf absent')
                assert seen.strip() == 'absent', seen
            finish(pair)
        for own, path in enumerate(dirs):
            image = (path / 'form.volume').read_bytes()
            assert values[own].encode() in image and values[1 - own].encode() not in image, 'peer bytes in volume'
        print('PASS: synced worker files survive SIGKILL and follow only their directory', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit('usage: python3 -IBS test_bank_home.py FORM-KERNEL JCODE WORKER_PROTOCOL.PY')
    exercise(*sys.argv[1:3], contract(sys.argv[3]))
