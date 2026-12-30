"""Offline release acceptance. No sockets exposed, AWS calls or real accounts."""
import argparse
from contextlib import ExitStack
import math
import os
from pathlib import Path
import statistics
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / 'kernel/tenant'))
import build
import serve
import volume
from test_bank_worker import contract
from test_host import Fixture, require, verify_release


def admitted(suite, proc):
    worker = suite.Worker(proc, timeout=15)
    n = worker.send('probe_env', working_dir=worker.workdir, wire_form_v1=True)
    frame = worker.receive(n, 'env_info')
    assert not frame.get('wire_form_v1_ack') and not frame.get('status_v1')
    assert frame['info']['working_dir'] == '/home/jcode' and frame['info']['os'] == 'linux'
    worker.timeout = 40
    return worker


def has_vm(directory):
    fds = {os.readlink(fd) for fd in (directory / 'fd').iterdir()}
    return '/dev/kvm' in fds and any('kvm-vm' in f for f in fds) and any('kvm-vcpu' in f for f in fds)


def wait_vm(pid):
    # Inspect only processes started under the synthetic client, not other KVM jobs.
    end = time.monotonic() + 15
    while time.monotonic() < end:
        todo = [str(pid)]
        while todo:
            current = todo.pop()
            directory = Path('/proc') / current
            try:
                todo.extend((directory / 'task' / current / 'children').read_text().split())
                if (directory / 'comm').read_text().strip() != 'form-kernel':
                    continue
                if has_vm(directory):
                    return directory
            except (ProcessLookupError, FileNotFoundError):
                pass
        time.sleep(.02)
    raise AssertionError('no live Form KVM vCPU observed in this channel')


def workflows(suite, left, right):
    with left.channel('a') as a, right.channel('b') as b:
        first, second = admitted(suite, a), admitted(suite, b)
        # Same paths and request IDs in different account VMs.
        one = first.start('bash', command='sleep 2; echo A > name; pwd')
        two = second.start('bash', command='sleep 2; echo B > name; pwd')
        vm_a, vm_b = wait_vm(a.pid), wait_vm(b.pid)
        # The first VM must still hold a vCPU after finding the second.
        assert one == two and vm_a != vm_b and has_vm(vm_a)
        assert first.result(one).strip() == second.result(two).strip() == '/home/jcode'
        first.read('name', 'A\n')
        second.read('name', 'B\n')
        suite.tools(first, 'A')
        suite.tools(second, 'B')
        suite.separated(first, second)
        print('PASS: simultaneous KVM vCPUs over SSH, two accounts, six Jcode tools and shell hooks', flush=True)
        # An acknowledged guest fsync is still only on a disposable copy until
        # the complete tool receipt is authorized. Wait for that copy to change.
        before = volume.restore(left.state, left.account)
        n = first.start('bash', command='echo cancelled > name; sync name; sleep 35')
        wait_vm(a.pid)
        wait_staged(left, b'cancelled\n')
        first.send('cancel', id=n)
        echo = first.send('probe_env', health_only=True)
        assert first.receive(echo, 'env_info')['info']['working_dir'] is None
        first.read('name', 'A\n')
        assert volume.restore(left.state, left.account) == before + 1
        second.read('name', 'B\n')
        print('PASS: live cancellation discarded synced staging, preserved prior checkpoint and peer', flush=True)
    with left.channel('loss', lost=True) as interrupted:
        writer = admitted(suite, interrupted)
        previous = volume.restore(left.state, left.account)
        writer.start('bash', command='echo interrupted > name; sync name; sleep 35')
        wait_staged(left, b'interrupted\n')
        interrupted.kill()
    with left.channel('replacement') as proc:
        fresh = admitted(suite, proc)
        assert volume.restore(left.state, left.account) == previous + 1
        fresh.read('name', 'A\n')
        fresh.read('worker-note.txt', suite.note('A', 'accepted'))
    assert not list(left.state.glob('txn-*')) and not (left.state / 'publishing').exists()
    print('PASS: lost SSH session, fresh cold workspace and exact acknowledged edits, no replay', flush=True)


def wait_staged(fixture, marker):
    end = time.monotonic() + 15
    while time.monotonic() < end:
        for path in fixture.state.glob('txn-*/form.volume'):
            if marker in path.read_bytes():
                return
        time.sleep(.03)
    raise AssertionError('guest did not sync into its staging volume')


def recovery(suite, fixture):
    base = fixture.directory
    other = Fixture(base / 'new-device', fixture.release, fixture.account, fixture.state)
    assert other.fingerprint != fixture.fingerprint
    drain = fixture.etc / 'form-sandbox/drain'
    with fixture.channel('warm', refused=True) as proc:
        worker = admitted(suite, proc)
        before = volume.restore(fixture.state, fixture.account)
        with other.channel('conflict', refused=True) as denied:
            # The authenticated second key must be refused before any input.
            assert denied.wait(12) != 0
        drain.touch()
        worker.start('bash', command='echo drained > name')
    assert volume.restore(fixture.state, fixture.account) == before
    # Keep this source drained. Recreate only committed state with the sealed
    # offline tool, first into a backup, then into a new independent workspace.
    def command(*args):
        return build.run('/usr/bin/python3', '-IBS', fixture.release / 'checkpoint.py', *args).strip()
    receipt = command('inspect', fixture.state, fixture.account)
    backup, restored = base / 'backup', base / 'restored'
    assert command('copy', fixture.state, fixture.account, receipt, backup) == receipt
    assert command('copy', backup, fixture.account, receipt, restored) == receipt
    assert not (restored / 'device').read_bytes()
    other.state = restored
    with other.channel('cold') as proc:
        worker = admitted(suite, proc)
        worker.read('name', 'A\n')
        worker.read('worker-note.txt', suite.note('A', 'accepted'))
    assert command('inspect', backup, fixture.account) == command('inspect', fixture.state, fixture.account) == receipt
    print('PASS: live key exclusion, warm drain, offline backup, independent recovery and device turnover', flush=True)
    return other


def load(suite, fixture, width, count):
    elapsed = []
    before = volume.restore(fixture.state, fixture.account)
    with ExitStack() as stack:
        workers = [admitted(suite, stack.enter_context(fixture.channel(f'channel-{i}'))) for i in range(width)]
        start = time.monotonic()
        for i in range(0, count, width):
            live = []
            for j, worker in enumerate(workers[:count-i]):
                number = i + j
                cmd = f'echo {number} >> accepted; printf %s {number}'
                live.append((worker, number, time.monotonic(), worker.start('bash', command=cmd)))
            for worker, number, sent, request in live:
                assert worker.result(request).strip() == str(number)
                elapsed.append(time.monotonic() - sent)
        duration = time.monotonic() - start
    with fixture.channel('audit') as proc:
        final = admitted(suite, proc)
        numbers = final.call('bash', command='cat accepted').strip().splitlines()
        assert sorted(map(int, numbers)) == list(range(count))
    assert volume.restore(fixture.state, fixture.account) == before + width + count + 2
    print(f'PASS: {count} cold VM appends, {width} SSH channels, no duplicates or missing writes; '
          f'{duration:.2f}s total, response p50={statistics.median(elapsed):.3f}s '
          f'p95={sorted(elapsed)[math.ceil(.95*count)-1]:.3f}s (includes queue and read order)', flush=True)


def budget():
    # Run under a fresh user unit. The test clients and both fake hosts share
    # this one budget, unlike production where each host gets a separate slice.
    prefix, sep, name = Path('/proc/self/cgroup').read_text().strip().partition('::/')
    require(prefix == '0' and sep and name, 'expected a private v2 cgroup')
    group = Path('/sys/fs/cgroup') / name
    serve.limits(group)
    return group


def report(group):
    require(budget() == group, 'test budget changed')
    for source, keys in [('memory.events', ('oom', 'oom_kill')), ('pids.events', ('max',))]:
        events = dict(row.split() for row in (group / source).read_text().splitlines())
        for key in keys:
            require(events[key] == '0', f'{source} {key}: {events[key]}')
    peak = int((group / 'memory.peak').read_text()) / (1 << 20)
    tasks = int((group / 'pids.peak').read_text())
    print(f'PASS: aggregate cgroup limits, peak {peak:.1f} MiB and {tasks} tasks, no OOM or task denial')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('release', type=Path)
    parser.add_argument('fingerprint')
    parser.add_argument('suite', type=Path)
    parser.add_argument('--channels', type=int, choices=range(1, 9), default=4)
    parser.add_argument('--writes', type=int, default=16)
    parser.add_argument('--check-limits', action='store_true', help='require a fresh, constrained cgroup v2 unit')
    args = parser.parse_args()
    require(__debug__ and 1 <= args.writes <= 2048, 'invalid test budget')
    root = args.release.resolve(strict=True)
    group = budget() if args.check_limits else None
    verify_release(root, args.fingerprint)
    assert 'portable artifact' in build.run(root / 'form-os', 'check')
    suite = contract(args.suite)
    os.umask(0o077)
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as scratch:
        base = Path(scratch).resolve()
        left, right = (Fixture(base / suffix, root, suffix * 64) for suffix in ('a', 'b'))
        workflows(suite, left, right)
        recovered = recovery(suite, left)
        load(suite, recovered, args.channels, args.writes)
    if group:
        report(group)
    print('PASS release', args.fingerprint, '(offline SSH fixture, not EC2/EIC)')


if __name__ == '__main__':
    main()
