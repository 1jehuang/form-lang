"""Lose one real exec-worker, not its bank or pipes, on a live Form pair.

The common, unprivileged guest parent only starts and waits for children. The
workers own stdio directly between barriers. This tests process replacement,
not transport reconnect, descendant cleanup, or persistence through reboot.
"""

import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive
from test_bank_canary import topology
from test_bank_worker import RUNTIME, contract, program

# The first child normally exits at EOF (B). Only wait status 137 plus a
# failed liveness check permit one explicit replacement. No request relay.
PARENT = r'''
umask 077
cd /home/jcode
for generation in 1 2; do
    test ! -e "$JCODE_HOME" && test ! -L "$JCODE_HOME" || exit 1
    exec 3<&0
    /usr/local/bin/jcode --no-update server exec-worker <&3 3<&- &
    child=$!
    exec 3<&-
    printf 'spawn %010d\n' "$child"
    if wait "$child" 2>/dev/null; then exit 0; else status=$?; fi
    test "$generation:$status" = 1:137 || exit "$status"
    if kill -0 "$child" 2>/dev/null; then exit 1; fi
    printf 'reaped %010d\n' "$child"
    IFS= read -r answer && test "$answer" = restart || exit 1
    export XDG_RUNTIME_DIR="$XDG_RUNTIME_DIR-new"
    export JCODE_HOME="$XDG_RUNTIME_DIR/state"
done
'''


def connect(suite, end):
    line = receive(end.stdout, len(b'spawn 0000000000\n'), 30)
    assert line.startswith(b'spawn '), line
    pid = int(line[6:-1])
    assert pid > 1 and line == b'spawn %010d\n' % pid, line
    return suite.Worker(end, timeout=30), pid


def identify(worker, pid, runtime, previous=None):
    """Match the parent's child to the hook's PPID and a post-boot runtime tag."""
    worker.probe()
    command = 'set -eu; test "$(id -u)" = 10001; marker="$XDG_RUNTIME_DIR/.tag"; '
    if previous is None:
        previous = os.urandom(16).hex()
        command += f'test ! -e "$marker"; printf "%s\\n" {previous} > "$marker"; '
    command += ('IFS= read -r tag < "$marker"; '
                'printf "%s:%s:%s:%s" "$PPID" "$XDG_RUNTIME_DIR" "$JCODE_HOME" "$tag"')
    outcome = worker.receive(worker.hook(command), 'hook_result')['outcome']
    expected = f'{pid}:{runtime}:{runtime}/state:{previous}'
    assert outcome == dict(exit_code=0, stdout=expected, stderr='', timed_out=False), outcome
    return previous


def exercise(launcher, portable, suite):
    start = time.monotonic()
    with program(portable) as args:
        # Seed only a second public runtime directory, never the workspace
        # witnesses. Use the identical parent in both banks.
        seed = args[args.index(RUNTIME + '/.seed') + 1]
        before = args.index('--')
        args[before:before] = ['--file', RUNTIME + '-new/.seed', seed]
        args[-1] = PARENT
        with Pair(launcher, args) as p:
            a, old = connect(suite, p.a)
            b, peer = connect(suite, p.b)
            identify(a, old, RUNTIME)
            tag = identify(b, peer, RUNTIME)
            child = topology(p.pid)
            suite.tools(a, 'A')
            suite.tools(b, 'B')
            suite.separated(a, b)
            assert a.call('bash', command='test ! -e worker-ledger.txt && printf empty').strip() == 'empty'

            # The only post-start frame to the old worker injects a fault in
            # its own guest. Neither its result nor the lost call's receipt
            # may precede the wait barrier, interpose later, or trail EOF.
            suite.begin_loss(a)
            a.hook(f'test "$PPID" = {old} && kill -KILL "$PPID"')
            barrier = b'reaped %010d\n' % old
            seen = receive(p.a.stdout, len(barrier), 30)
            assert seen == barrier, seen
            identify(b, peer, RUNTIME, tag)
            assert topology(p.pid) == child
            print(f'PASS: observed append, A pid={old} reaped, B pid={peer} live in gap', flush=True)

            assert p.a.stdin.write(b'restart\n') == 8
            fresh, new = connect(suite, p.a)
            assert new != old
            identify(fresh, new, RUNTIME + '-new')
            # Cross the lost command's five-second sleep before reconciling.
            delayed = fresh.start('bash', command='sleep 6 && printf observed')
            identify(b, peer, RUNTIME, tag)
            assert fresh.result(delayed).strip() == 'observed'
            suite.check_reconnect(fresh, b)
            assert topology(p.pid) == child
            p.a.stdin.close()
            assert not receive(p.a.stdout, 1, 12), 'A reply after EOF'
            identify(b, peer, RUNTIME, tag)
            assert topology(p.pid) == child
            p.b.stdin.close()
            assert p.wait(16) == 0
            for stream in p.log, p.a.stderr, p.b.stderr, p.b.stdout:
                assert not receive(stream, 1, 1), 'unexpected trailing output'
    print(f'PASS: A pid={old}->{new}, fresh runtime, one ledger entry, separate notes, '
          f'B pid={peer} unchanged, clean EOF ({time.monotonic() - start:.3f}s)')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit('usage: python3 -IBS test_bank_restart.py FORM-KERNEL JCODE WORKER_PROTOCOL.PY')
    exercise(*sys.argv[1:3], contract(sys.argv[3]))
