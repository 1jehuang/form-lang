"""Developer-only resident cost calibration. No input or target selection."""
from contextlib import ExitStack
import os
from pathlib import Path
import signal
import socket
import struct
import subprocess
import sys
import tempfile

import machine
import service
from test_machine import Capture, initial, review_for


def check(label, actual, expected):
    if actual != expected:
        raise AssertionError(f'{label}: observed {actual}, expected {expected}')


def build(work):
    source = Path(__file__).resolve().with_name('count.c')
    flags = subprocess.check_output(['pkg-config', '--cflags', 'glib-2.0'],
                                    text=True, timeout=10).split()
    subprocess.run(['timeout', '-k', '2s', '20s', 'cc', '-shared', '-fPIC', '-O2',
                    '-fvisibility=hidden', '-Wall', '-Werror', *flags, source, '-o', 'count.so'],
                   cwd=work, env=os.environ | {'TMPDIR': work}, check=True, timeout=25)


def launch(work, peer):
    with ExitStack() as stack:
        fd = machine.sealed(machine.IMAGE)
        stack.callback(os.close, fd)
        argv = machine.command(f'/proc/self/fd/{fd}')
        i = argv.index('-serial')
        check('serial profile', argv[i+1], 'stdio')
        argv[i:i+2] = ['-chardev', f'socket,id=uart,fd={peer.fileno()}', '-serial', 'chardev:uart']
        args = ['timeout', '-k', '2s', '45s', 'prlimit', '--core=0', '--nofile=128',
                '--as=2147483648', '--fsize=0', '--cpu=30', '--', *argv, '-plugin', './count.so']
        return subprocess.Popen(args, cwd=work, pass_fds=(fd, peer.fileno()), start_new_session=True,
                                env={'PATH': os.environ['PATH'], 'LC_ALL': 'C'},
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)


def packet(epoch, code=b'', arg=0, cancel=False):
    return struct.pack('<QBBH', epoch, cancel, arg, len(code)) + code


def workload():
    # Every full packet contains only legal operations. Include both arithmetic wraps.
    full = {i: packet(0, bytes([i % 3]) * 256, i) for i in range(16)}
    yield 'full', full, {i: 3 for i in full}
    yield 'sparse', {3: packet(1), 12: packet(1, b'\x01\xff\x02')}, {3: 3, 12: 2}
    yield 'wrap', {0: packet(1, cancel=True), 5: b'', 14: packet(1, b'\x02\x01')}, {0: 1, 5: 0, 14: 3}


def structured_workload():
    # Use exactly the service frontend. No guest answer is an input.
    jobs = {1: {'epoch': 0, 'bitset': '101' * 85},
            12: {'epoch': 0, 'hamming': ['ab55' * 15 + 'ff', 'a0ff' * 15 + '00']}}
    packets = {i: service._packet(job) for i, job in jobs.items()}
    yield 'structured', packets, {1: 3, 12: 3}


def peak_workload():
    code = b'\x02' * 255 + b'\xff'
    packets = {i: packet(0, code, 255) for i in range(16)}
    yield 'peak', packets, {i: 2 for i in packets}


def exercise(uart, batches, fuel):
    wire = Capture(uart)
    cursor, paid = 15, 0
    with machine.predictor() as model:
        ledger = {i: (0, fuel) for i in range(16)}
        vm = machine.Machine(wire, model, initial(ledger), review_for(ledger))
        check('boot bytes', wire.sizes, (266, 20))
        for name, packets, tags in batches:
            tx, rx = wire.sizes
            replies = vm.batch(packets)
            counts = len(wire.sent) - tx, len(wire.received) - rx
            check(name, counts, (2 + sum(19 + len(p) for p in packets.values()), 12 + 35*len(packets)))
            if name == 'structured':
                check('count and distance', replies, {1: (3, 170, 1, 0), 12: (3, 113, 1, 7)})
            if name == 'peak':
                check('peak batch bytes', counts, (4594, 572))
                check('invalid, charged 256', replies, {i: (2, 0, 1, 0) for i in range(16)})
            if name == 'full':
                check('max batch', sum(counts), 5166)
            print(f'{name}: sent={counts[0]} received={counts[1]}')
            order = sorted(packets, key=lambda i: (i-cursor-1) % 16)
            check('owner order', list(replies), order)
            check('tags', {i: r[0] for i, r in replies.items()}, tags)
            cursor = order[-1]
            paid += sum(tag in (2, 3) for tag in tags.values())
        tx, rx = wire.sizes
        vm.finish()
        check('stop bytes', (len(wire.sent) - tx, len(wire.received) - rx), (2, 12))
    print(f'total: sent={len(wire.sent)} received={len(wire.received)} paid={paid}')
    return wire, paid


def measure(work, batches, fuel):
    uart, peer = socket.socketpair()
    with uart:
        with peer:
            proc = launch(work, peer)
        try:
            wire, paid = exercise(uart, batches, fuel)
            out, _ = proc.communicate(timeout=5)
            check('guest exit', proc.returncode, 33)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait(timeout=5)
            proc.stdout.close()
    observed = tuple(map(int, out.split()))
    check('ready stage scrub invoke wrapper', observed, wire.invoice())
    if observed[3] > 11538 * paid:
        raise AssertionError('Invoke exceeded aggregate bound')
    print('ready stage scrub invoke wrapper:', *observed, '(Lean invoice matched)')
    return observed, wire.sizes


def check_peak(observed, frames):
    check('peak slices', observed, (886, 20688, 66016, 184608, 48))
    check('peak aggregate', sum(observed), 272246)
    check('peak session bytes', frames, (4862, 604))
    check('peak session total', sum(frames), 5466)
    print(f'peak: selected instructions={sum(observed)} session bytes={sum(frames)}')


def main():
    if len(sys.argv) != 1:
        raise SystemExit('no arguments accepted')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        build(work)
        mixed, frames = measure(work, workload(), 1024)
        check('mixed slices', mixed, (1904, 20751, 78394, 139040, 57))
        check('mixed session bytes', frames, (5014, 803))
        structured, frames = measure(work, structured_workload(), 255)
        check('structured slices', structured, (530, 2541, 8252, 15418, 6))
        check('structured session bytes', frames, (835, 114))
        check_peak(*measure(work, peak_workload(), 256))


if __name__ == '__main__':
    main()
