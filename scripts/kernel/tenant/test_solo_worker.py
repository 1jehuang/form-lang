"""Offline KVM acceptance through two independent `form-os worker` launches.

Only disposable volumes, private pipes and the reviewed descriptor-only suite.
Never execute the portable CLI on the host or replay a call after transport loss.
"""

from contextlib import contextmanager, suppress
import hashlib
import os
from pathlib import Path
import resource
import select
import signal
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import receive
from test_bank_canary import topology
from test_bank_volume import settle
from test_bank_worker import CLI, contract

HOME = '/persist/project'
TIMEOUT = 30


def nonblocking():
    # Run only in the child of this single-threaded test. The parent's pipe
    # ends have independent flags, so setting them after Popen would not test it.
    os.set_blocking(0, False)
    os.set_blocking(1, False)


@contextmanager
def launch(top, args, *, stdin=subprocess.PIPE, stdout=subprocess.PIPE, nonblock=False):
    env = dict(PATH='/usr/bin:/bin', LANG='C', TMPDIR=str(top))
    with subprocess.Popen(args, stdin=stdin, stdout=stdout, stderr=subprocess.PIPE,
                          cwd=top, env=env, bufsize=0, start_new_session=True,
                          preexec_fn=nonblocking if nonblock else None) as proc:
        try:
            yield proc
        except BaseException:
            # Only a failing test kills the group. The loss test kills the
            # adapter alone and observes its children exit independently.
            with suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait(TIMEOUT)
            raise


def refused(top, args, reason, status=126, **streams):
    with launch(top, args, **streams) as proc:
        # Reject without waiting for a request or EOF from the caller.
        code = proc.wait(TIMEOUT)
        assert code == status, (reason, code)
        if proc.stdout is not None:
            assert not receive(proc.stdout, 1, TIMEOUT), reason
        assert receive(proc.stderr, 1, TIMEOUT), reason


def controls(top, launcher, cli, volume):
    cmd = [launcher, 'worker', cli, volume]
    refused(top, [launcher, '--kvm', *cmd[1:]], 'VM flag', 64)
    refused(top, [*cmd, '--pair'], 'extra arguments', 64)
    # A valid ELF padded to the reviewed size. A length check is not a pin.
    wrong = top / 'other-cli'
    wrong.write_bytes(Path('/usr/bin/true').read_bytes())
    os.truncate(wrong, cli.stat().st_size)
    wrong.chmod(0o700)
    refused(top, [launcher, 'worker', wrong, volume], 'CLI pin')
    volume.chmod(0o755)
    refused(top, cmd, 'public volume')
    volume.chmod(0o700)
    unrelated = volume / 'other'
    unrelated.write_bytes(b'not a volume')
    refused(top, cmd, 'general-purpose directory')
    assert unrelated.read_bytes() == b'not a volume'
    unrelated.unlink()
    alias = top / 'alias'
    alias.symlink_to(volume, target_is_directory=True)
    refused(top, [launcher, 'worker', cli, alias], 'indirect volume')
    pending = volume / 'form.pending'
    pending.symlink_to(wrong)
    refused(top, cmd, 'indirect staging record')
    assert pending.is_symlink()
    pending.unlink()
    pending.touch(mode=0o600)
    pending.chmod(0o644)
    refused(top, cmd, 'readable staging record')
    pending.chmod(0o600)
    duplicate = top / 'other-name'
    duplicate.hardlink_to(pending)
    refused(top, cmd, 'shared staging record')
    duplicate.unlink()
    os.truncate(pending, 67108889)
    refused(top, cmd, 'oversized staging record')
    assert pending.stat().st_size == 67108889
    pending.unlink()
    refused(top, cmd, 'non-pipe input', stdin=subprocess.DEVNULL)
    refused(top, cmd, 'non-pipe output', stdout=subprocess.DEVNULL)
    rd, wr = os.pipe()
    with os.fdopen(rd, 'rb') as source, os.fdopen(wr, 'wb') as sink:
        refused(top, cmd, 'same pipe', stdin=source, stdout=sink)
        sink.close()
        assert not receive(source, 1, TIMEOUT), 'reply on shared pipe'
    assert not any(volume.iterdir()), 'refusal changed the fresh volume'
    print('PASS: worker flags, CLI pin, unsuitable volumes and pipes rejected', flush=True)


def machine(proc):
    # At a protocol barrier the adapter guards one watchdog. Inspect only
    # its child tree, never unrelated VMs or host processes.
    watchdog, = Path(f'/proc/{proc.pid}/task/{proc.pid}/children').read_text().split()
    tree = int(watchdog), int(topology(watchdog))
    for pid in tree:
        fields = Path(f'/proc/{pid}/status').read_text().splitlines()
        state = dict(field.split(':', 1) for field in fields)
        assert state['NoNewPrivs'].strip() == '1', 'privilege gain not disabled'
        assert state['Seccomp'].strip() == '2', 'missing seccomp filter'
        for kind, ceiling in ((resource.RLIMIT_CORE, 0), (resource.RLIMIT_CPU, 3600),
                              (resource.RLIMIT_AS, 3 << 30), (resource.RLIMIT_NOFILE, 128),
                              (resource.RLIMIT_FSIZE, 67108888)):
            soft, hard = resource.prlimit(pid, kind)
            assert 0 <= soft <= hard <= ceiling, (kind, soft, hard)
    return tree


def lose_adapter(proc, processes):
    # pidfds observe exit even if a killed process is not yet reaped. Keep
    # the writer open: EOF from the client must not be what stops the VM.
    fds = []
    try:
        for pid in processes:
            fds.append(os.pidfd_open(pid))
        proc.kill()
        for fd in fds:
            assert select.select([fd], [], [], TIMEOUT)[0], 'orphaned worker process'
    finally:
        for fd in fds:
            os.close(fd)


@contextmanager
def worker(top, launcher, cli, volume, suite, *, crash=False, nonblock=False):
    with launch(top, [launcher, 'worker', cli, volume], nonblock=nonblock) as proc:
        w = suite.Worker(proc, workdir=HOME, timeout=TIMEOUT)
        w.probe()
        identity = w.call('bash', command=(
            'test "$HOME" = "$PWD" && test ! -e /home/jcode && test ! -L /home/jcode && '
            'test "$JCODE_HOME" = "$XDG_RUNTIME_DIR/state" && '
            'test -z "${JCODE_EXECUTION_ID-}${JCODE_MOBILE_GRANT_B64-}${JCODE_EXECUTION_ACCOUNT_SHA256-}" && '
            'printf "%s:%s:%s" "$PWD" "$(id -u)" "$(id -g)"'))
        assert identity.strip() == f'{HOME}:1000:1000', 'worker identity or environment'
        tree = machine(proc)
        yield w, tree[1]
        assert machine(proc) == tree, 'worker changed behind a live channel'
        if crash:
            lose_adapter(proc, tree)
        else:
            proc.stdin.close()
        code = proc.wait(TIMEOUT)
        assert code == (-signal.SIGKILL if crash else 0), ('worker exit', code)
        for stream in proc.stdout, proc.stderr:
            assert not receive(stream, 1, TIMEOUT), 'unexpected trailing output or diagnostic'
        settle(volume)


def exercise(launcher, cli, suite):
    with cli.open('rb') as f:
        if hashlib.file_digest(f, 'sha256').hexdigest() != CLI:
            raise ValueError('unexpected portable Jcode worker')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as scratch:
        top = Path(scratch).resolve()
        left, right = top / 'a', top / 'b'
        for volume in left, right:
            volume.mkdir(mode=0o700)
        controls(top, launcher, cli, left)
        first, second = (os.urandom(32).hex() + '\n' for _ in range(2))
        path = 'sentinel.txt'
        with worker(top, launcher, cli, right, suite, nonblock=True) as (b, peer):
            with worker(top, launcher, cli, left, suite, crash=True) as (a, guest):
                assert guest != peer, 'expected two live VMs'
                print('PASS: separate one-vCPU KVM guests, NoNewPrivs=1 and Seccomp=2', flush=True)
                suite.exercise_pair(a, b)
                a.call('write', file_path=path, content=first)
                b.call('write', file_path=path, content=second)
                a.read(path, first)
                b.read(path, second)
                refused(top, [launcher, 'worker', cli, left], 'held volume')
                # Require explicit durability before loss. The final, in-flight
                # ledger operation has unknown effects and is never replayed.
                sync = f'sync {path} worker-note.txt worker-private-A.txt && printf synced'
                assert a.call('bash', command=sync).strip() == 'synced'
                suite.begin_loss(a)
            b.probe()
            b.read(path, second)
            with worker(top, launcher, cli, left, suite) as (replacement, guest):
                assert guest != peer
                suite.separated(replacement, b)
                replacement.read(path, first)
            b.probe()
            b.read(path, second)
            print('PASS: root SIGKILL with open input, synced replacement and live peer', flush=True)
            suite.cancel_before_eof(b)
        with worker(top, launcher, cli, right, suite) as (reopened, _):
            suite.check_after_eof(reopened)
            reopened.read(path, second)
            reopened.read('worker-note.txt', suite.note('B', 'accepted'))
        for volume, own, other in ((left, first, second), (right, second, first)):
            image = (volume / 'form.volume').read_bytes()
            assert own.encode() in image and other.encode() not in image, 'volume contents'
    print('PASS: graceful EOF, reopen and private same-name files')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit('usage: python3 -IBS test_solo_worker.py FORM-OS JCODE WORKER_PROTOCOL.PY')
    exercise(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve(strict=True),
             contract(sys.argv[3]))
