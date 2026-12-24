"""Offline, disposable Jcode workers on one running Form kernel and one vCPU.

Use the reviewed portable Linux CLI and the backend's descriptor-only contract
suite. No account home, SSH credentials, network or worker key is used.
"""

from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import shutil
import sys
import tempfile
from types import ModuleType

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive
from test_bank_canary import topology

CLI = 'c0aa9524978bc40c74b01b3899c710aa960719ded759ec938040cbad24b059d3'
# infra/jcode-cloud/execution/tests/worker_protocol.py at 6131f97.
SUITE = '28ff2fa7b3aa051b4272802c35fe0e0aca0f7ec5c85a390f6332d3e8b31956d9'
HOME = '/home/jcode'
RUNTIME = '/run/jcode/runtime/worker-fixture'


def contract(path):
    data = Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest() != SUITE:
        raise ValueError('unexpected worker protocol suite')
    module = ModuleType('worker_protocol')
    exec(compile(data, str(path), 'exec'), vars(module))
    return module


@contextmanager
def program(portable):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as scratch:
        binary = Path(scratch) / 'jcode'
        # Hash the private copy that Pack will read. Never run it on the host.
        shutil.copyfile(portable, binary)
        with binary.open('rb') as f:
            if hashlib.file_digest(f, 'sha256').hexdigest() != CLI:
                raise ValueError('unexpected portable Jcode worker')
        seed = binary.parent / 'seed'
        seed.write_bytes(b'public fixture\n')
        args = ['--memory', 1280, '--wall-ms', 160000, '--ticks', 18000,
                '--elf', '/usr/local/bin/jcode', binary, '--file', HOME+'/.seed', seed,
                '--file', RUNTIME+'/.seed', seed]
        for path in ['/bin/sh', '/bin/bash', '/usr/bin/bash', '/usr/bin/cat',
                     '/usr/bin/sleep', '/usr/bin/id', '/usr/bin/printf']:
            args += ['--elf', path, path]
        env = dict(HOME=HOME, USER='jcode', LOGNAME='jcode', SHELL='/bin/sh', LANG='C.UTF-8',
                   PATH='/usr/local/bin:/usr/bin:/bin', XDG_RUNTIME_DIR=RUNTIME,
                   JCODE_HOME=RUNTIME+'/state', TMPDIR='/tmp', JCODE_NO_TELEMETRY='1',
                   JCODE_NO_UPDATE='1', JCODE_TEST_SESSION='1')
        for key, value in env.items():
            args += ['--env', f'{key}={value}']
        yield [*args, '--', '/bin/bash', '-euc',
               'umask 077; cd /home/jcode; exec /usr/local/bin/jcode --no-update server exec-worker']


def exercise(launcher, portable, suite):
    with program(portable) as args, Pair(launcher, args) as p:
        a, b = (suite.Worker(end, timeout=30) for end in (p.a, p.b))
        for w in a, b:
            w.probe()
            identity = w.call('bash', command=(
                'test "$HOME" = "$PWD" && test "$JCODE_HOME" = "$XDG_RUNTIME_DIR/state" && '
                'test -z "${JCODE_EXECUTION_ID-}${JCODE_MOBILE_GRANT_B64-}${JCODE_EXECUTION_ACCOUNT_SHA256-}" && '
                'printf "%s:%s" "$(id -u)" "$(id -g)"'))
            assert identity.strip() == '10001:10001', identity
        child = topology(p.pid)
        suite.exercise_pair(a, b)
        # No per-account values in the shared boot archive. Same path in
        # each live bank, distinct unpredictable post-seed bytes.
        values = [''.join(os.urandom(64).hex() + '\n' for _ in range(64)) for _ in range(2)]
        for w, value in zip((a, b), values):
            w.call('write', file_path='sentinel.txt', content=value)
        for w, value in zip((a, b), values):
            w.read('sentinel.txt', value)
        assert topology(p.pid) == child
        p.a.stdin.close()
        assert not receive(p.a.stdout, 1, 12), 'A reply after EOF'
        b.probe()
        b.read('sentinel.txt', values[1])
        assert topology(p.pid) == child
        p.b.stdin.close()
        assert p.wait(16) == 0
        for stream in p.log, p.a.stderr, p.b.stderr, p.b.stdout:
            assert not receive(stream, 1, 1), 'unexpected trailing output'
    print('PASS: one live kernel, distinct post-seed data at the same path, peer served requests after EOF')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit('usage: python3 -IBS test_bank_worker.py FORM-KERNEL JCODE WORKER_PROTOCOL.PY')
    exercise(*sys.argv[1:3], contract(sys.argv[3]))
