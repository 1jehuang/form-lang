"""Regression for two live user contexts sharing one development KVM backend."""

import os
from pathlib import Path
import struct
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive

FRAME = struct.Struct('<QQQ16s')
EPOCHS = 16
YIELDS = 64


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def topology(watchdog):
    """Sample only this Pair tree at a barrier, not unrelated host processes."""
    def children(pid):
        tasks = list(Path(f'/proc/{pid}/task').iterdir())
        # KVM may add kernel threads (e.g. its PIT). Count vCPUs by fd, not TID.
        names = sorted((task / 'comm').read_text().strip() for task in tasks)
        print(f'pid={pid} tasks={names}', flush=True)
        return [child for task in tasks for child in (task / 'children').read_text().split()]

    def kvm_fds(pid):
        links = (os.readlink(fd) for fd in Path(f'/proc/{pid}/fd').iterdir())
        return sorted(link for link in links if 'kvm' in link)

    workers = children(watchdog)
    check(len(workers) == 1 and not kvm_fds(watchdog), 'expected one guarded VM worker')
    worker, = workers
    check(not children(worker), 'unexpected nested worker')
    fds = kvm_fds(worker)
    print(f'watchdog={watchdog} worker={worker} KVM fds={fds}', flush=True)
    check(len(fds) == 3 and fds.count('/dev/kvm') == 1 and
          sum('kvm-vm' in fd for fd in fds) == 1 and
          sum('kvm-vcpu' in fd for fd in fds) == 1, 'expected one VM and one vCPU')
    return worker


def exercise(launcher, guest, samples):
    start = time.monotonic()
    # This test measures state continuity, not switch latency. Under CPU
    # contention 2,080 handoffs can exceed 12s. Keep per-frame deadlines and
    # test the short wall watchdog separately in test_bank_io.py.
    with Pair(launcher, ['--memory', 256, '--wall-ms', 60000, '--ticks', 9000, '--', guest]) as p:
        streams = (p.a, p.b)

        def read(index, epoch):
            where = f'worker {index} epoch {epoch}'
            data = receive(streams[index].stdout, FRAME.size, 13)
            if len(data) != FRAME.size:
                for stream in streams:
                    stream.stdin.close()
                error = receive(streams[index].stderr, 1, 1)
                status = p.wait(13)
                raise AssertionError(f'{where}: short reply ({len(data)} bytes), code={list(error)}, '
                                     f'launcher={status}, elapsed={time.monotonic() - start:.3f}s')
            *words, entropy = FRAME.unpack(data)
            check(any(entropy) and entropy not in samples, f'{where}: zero or repeated entropy')
            samples.add(entropy)
            return words, int.from_bytes(entropy[:8], 'little')

        try:
            (first, a), (second, b) = (read(i, 'startup') for i in range(2))
            check(first == second and all(first), 'code, BSS or initial stack address mismatch')
            print('same code/BSS/stack:', *(hex(word) for word in first))
            previous = [a, b]
            worker = topology(p.pid)
            for epoch in range(EPOCHS):
                # Independent 64-bit words, with opposite low bits to force different
                # TLS slots, control words, carry and signals. Swap roles each epoch.
                tags = [(int.from_bytes(os.urandom(8), 'little') & ~1) | ((epoch ^ i) & 1)
                        for i in range(2)]
                for s, tag in zip(streams, tags):
                    check(s.stdin.write(struct.pack('<Q', tag)) == 8, 'short challenge write')
                # Neither bank can reach EOF or start the next epoch until BOTH reply.
                for i, tag in enumerate(tags):
                    reply, _ = read(i, epoch)
                    check(reply == [tag ^ previous[i], YIELDS, 10 + 2 * (tag & 1)],
                          f'worker {i} epoch {epoch}: wrong history, count or signal')
                previous = tags
            check(topology(p.pid) == worker, 'worker changed between barriers')
        finally:
            for s in streams:
                s.stdin.close()
        status = p.wait(13)
        for fd in (p.a.stdout, p.a.stderr, p.b.stdout, p.b.stderr, p.log):
            check(not receive(fd, 1, 1), 'unexpected trailing output or diagnostics')
        check(status == 0, f'pair exit {status}')
    print(f'PASS both streams: {EPOCHS} epochs x {YIELDS} yields + {EPOCHS} handler yields '
          f'each, exit 0, clean EOF ({time.monotonic() - start:.3f}s)', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: test_bank_canary.py PATH/TO/form-kernel PATH/TO/BankProbe')
    paths = [Path(arg).resolve(strict=True) for arg in sys.argv[1:]]
    samples = set()
    # A second fresh pair only after a completely known success. No retries.
    for _ in range(2):
        exercise(*paths, samples)
    print(f'PASS {len(samples)} distinct nonzero 16-byte samples '
          f'(4 AT_RANDOM and {4 * EPOCHS} getrandom) across two boots')
