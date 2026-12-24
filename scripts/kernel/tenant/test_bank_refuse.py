"""Real production launcher options, inherited handles and stale-image refusals.

Use a disposable guest with only public files. No generated candidate code is
run. An altered sibling is structurally valid but must not enter its first vCPU.
"""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive


COMMAND = ['--memory', 256, '--wall-ms', 10000, '--', '/bin/echo', 'launched']


def attempt(host, options=(), adjust=None, *, success=False, reason=None):
    with Pair(host, [*options, *COMMAND], adjust=adjust) as p:
        p.a.stdin.close()
        p.b.stdin.close()
        status = p.wait(13)
        log = p.log.read()
        for stream in p.a, p.b:
            assert receive(stream.stdout, 64, 1) == (b'launched\n' if success else b'')
            assert not receive(stream.stderr, 64, 1)
        if success:
            assert status == 0 and not log, (status, log)
        elif reason is not None:
            assert status == 126 and reason in log, (status, log)
        elif options:
            assert status != 0 and b'invalid arguments' in log, (status, log)
        else:
            assert status == 126 and not log, (status, log)


def sources(actions):
    return {dst: src for op, src, dst in actions if op == os.POSIX_SPAWN_DUP2}


def fixtures(host):
    # Prove this caller really can start a pair. A missing KVM device or
    # misconfigured parent must not count as a security rejection.
    attempt(host, success=True)
    for option in '--kvm', '--tcg', '--pair', '--trace', '--stdin', '--report':
        attempt(host, [option])
    for fd in 0, 1, 3, 4, 5, 6:
        attempt(host, adjust=lambda a: a.append((os.POSIX_SPAWN_CLOSE, fd)))
        attempt(host, adjust=lambda a: os.set_blocking(sources(a)[fd], True))
    for src, dst in ((0, 3), (1, 4), (5, 6), (4, 5), (6, 2), (0, 1)):
        attempt(host, adjust=lambda a: a.append((os.POSIX_SPAWN_DUP2, src, dst)))
    print('PASS paired-only options and 18 descriptor refusals')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        candidate = Path(tmp) / host.name
        shutil.copy2(host, candidate)
        guest = candidate.with_suffix('.elf')
        data = host.with_suffix('.elf').read_bytes()
        guest.write_bytes(data)
        attempt(candidate, success=True)
        # The final non-load byte is not a privileged instruction. Altering
        # just that byte must fail on identity, not the load permission gate.
        altered = data[:-1] + bytes([data[-1] ^ 1])
        seal = host.parent / 'seal'
        def ranges(blob):
            return subprocess.run([seal], input=blob, capture_output=True,
                                  timeout=10, check=True).stdout
        assert ranges(data) == ranges(altered)
        for blob in (altered, data + b'\0', data[:-1]):
            guest.write_bytes(blob)
            attempt(candidate, reason=b'invalid supervisor or archive')
        print('PASS structurally valid wrong sibling, overlong and short image refused')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IBS test_bank_refuse.py PATH/TO/form-kernel')
    fixtures(Path(sys.argv[1]).resolve(strict=True))
