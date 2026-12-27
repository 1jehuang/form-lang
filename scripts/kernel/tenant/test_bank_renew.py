"""Renew one real Jcode worker on its own files beside its original peer.

Account A's worker is killed after a synced append but before its reply. That
ends A's bank. A fresh launch then takes A's released directory while B's first
worker keeps its process, pipes and files. The append must be there once, and
nothing is replayed. This is two VMs during recovery, not a bank reseeded in
place, and it uses no account, network or broker. Synthetic data only.
"""

import os
from pathlib import Path
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive
from test_bank_canary import topology
from test_bank_reopen import held
from test_bank_restart import identify
from test_bank_volume import settle
from test_bank_worker import RUNTIME, contract, program

WORK = '/persist/project'


def exercise(launcher, portable, suite, own):
    begin = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp, program(portable) as args:
        dirs = [Path(tmp) / name for name in 'ab']
        spare = Path(tmp) / 'spare'
        for path in (*dirs, spare):
            path.mkdir(mode=0o700)
        mine, other = dirs[own], dirs[1 - own]
        secret = [''.join(os.urandom(64).hex() + '\n' for _ in range(64)) for _ in dirs]
        base = ['--elf', '/usr/bin/sync', '/usr/bin/sync', *args]

        def start(*order):
            return Pair(launcher, [x for d in order for x in ('--volume', d)] + base)

        with start(*dirs) as old:
            ends = old.a, old.b
            workers = [suite.Worker(end, timeout=30) for end in ends]
            for w, value in zip(workers, secret):
                w.probe()
                w.call('write', file_path=WORK + '/notes.txt', content=value)
            a, b = workers[own], workers[1 - own]
            tag = identify(b, 1, RUNTIME)
            child = topology(old.pid)

            # A directory in use admits no second writer, and refusing one
            # disturbs neither account.
            with start(mine, spare) as rival:
                assert rival.wait(30) == 1, 'a held volume was admitted'
            a.read(WORK + '/notes.txt', secret[own])
            identify(b, 1, RUNTIME, tag)

            # The append is durable and visible, but its reply never arrives.
            a.start('bash', command=f'cd {WORK} && printf "once\\n" >>ledger && sync ledger && '
                                    'printf ready >started && sleep 30')
            for _ in range(100):
                got = a.receive(a.hook(f'test -e {WORK}/started && cat {WORK}/ledger; true'), 'hook_result')
                if got['outcome']['stdout'] == 'once\n':
                    break
                time.sleep(.05)
            else:
                raise AssertionError('append was never seen')
            a.hook('test "$PPID" = 1 && kill -KILL 1')
            assert not receive(ends[own].stdout, 1, 30), 'reply after the worker was killed'
            settle(mine)
            assert held(other), 'peer volume released'
            identify(b, 1, RUNTIME, tag)

            with start(mine, spare) as new:
                fresh, blank = (suite.Worker(end, timeout=30) for end in (new.a, new.b))
                fresh.probe()
                blank.probe()
                identify(fresh, 1, RUNTIME)
                fresh.read(WORK + '/notes.txt', secret[own])
                fresh.read(WORK + '/ledger', 'once\n')
                seen = blank.call('bash', command='test ! -e /persist/project && printf empty')
                assert seen.strip() == 'empty', seen
                # Both accounts work at once: A on its new kernel, B on its first.
                fresh.call('write', file_path=WORK + '/after.txt', content='renewed\n')
                identify(b, 1, RUNTIME, tag)
                b.read(WORK + '/notes.txt', secret[1 - own])
                b.call('write', file_path=WORK + '/after.txt', content='original\n')
                assert topology(old.pid) == child
                for end in new.a, new.b:
                    end.stdin.close()
                assert new.wait(30) == 0, 'renewed worker did not commit'
            settle(mine)
            image = (mine / 'form.volume').read_bytes()
            identify(b, 1, RUNTIME, tag)
            ends[1 - own].stdin.close()
            assert old.wait(30) == 1 << own, 'old launch must report only the killed bank'
        settle(*dirs)
        assert (mine / 'form.volume').read_bytes() == image, 'old launch wrote after release'
        for path, yes, no in (mine, secret[own], secret[1 - own]), (other, secret[1 - own], secret[own]):
            data = (path / 'form.volume').read_bytes()
            assert yes.encode() in data and no.encode() not in data, 'peer bytes in volume'
    print(f'PASS: worker {"AB"[own]} renewed on its files, append kept once, first peer worker '
          f'unchanged ({time.monotonic() - begin:.1f}s)', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit('usage: python3 -IBS test_bank_renew.py FORM-KERNEL JCODE WORKER_PROTOCOL.PY')
    for bank in 0, 1:
        exercise(*sys.argv[1:3], contract(sys.argv[3]), bank)
