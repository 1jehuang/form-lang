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
from test_media import Wire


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


def body_steps(packet):
    # Independent branch-length calculation for paid packets (fuel = length).
    value = packet[9]
    steps = 22
    for op in packet[12:]:
        if op == 0:
            steps += 21
        elif op == 1:
            steps += 37 if value == 255 else 38
            value = (value + 1) % 256
        elif op == 2:
            steps += 40 if value == 0 else 45
            value = (value - 1) % 256
        else:
            steps += 41
            break
    return steps


def peak_workload():
    code = b'\x02' * 255 + b'\xff'
    packets = {i: packet(0, code, 255) for i in range(16)}
    yield 'peak', packets, {i: 2 for i in packets}


def exercise(uart, batches, fuel):
    wire = Wire(uart, uefi=False)
    cursor = 15
    ready = stage = paid = invoke = bound = 0
    with machine.predictor() as model:
        vm = machine.Machine(wire, model, {i: (0, fuel) for i in range(16)})
        check('boot bytes', (wire.sent, wire.received), (266, 20))
        for name, packets, tags in batches:
            tx, rx = wire.sent, wire.received
            replies = vm.batch(packets)
            counts = wire.sent - tx, wire.received - rx
            check(name, counts, (2 + sum(19 + len(p) for p in packets.values()), 12 + 35*len(packets)))
            if name == 'peak':
                check('peak batch bytes', counts, (4594, 572))
                check('invalid, charged 256', replies, {i: (2, 0, 1, 0) for i in range(16)})
            if name == 'full':
                check('max batch', sum(counts), 5166)
            print(f'{name}: sent={counts[0]} received={counts[1]}')
            order = sorted(packets, key=lambda i: (i-cursor-1) % 16)
            check('owner order', list(replies), order)
            check('tags', {i: r[0] for i, r in replies.items()}, tags)
            ready += 22 + 16*16  # terminal miss
            for i in order:
                probes = (i-cursor-1) % 16 + 1
                cursor = i
                ready += 22 + 16*probes
                if tags[i] in (2, 3):
                    paid += 1
                    n = len(packets[i]) - 12
                    stage += 13 + 5*n if n else 12
                    invoke += body_steps(packets[i])
                    bound += 95*n + 75
        tx, rx = wire.sent, wire.received
        vm.finish()
        check('stop bytes', (wire.sent - tx, wire.received - rx), (2, 12))
    print(f'total: sent={wire.sent} received={wire.received} paid={paid} Invoke bound={bound}')
    return (ready, stage, 4126*paid, invoke, 3*paid), bound, (wire.sent, wire.received)


def measure(work, batches, fuel):
    uart, peer = socket.socketpair()
    with uart:
        with peer:
            proc = launch(work, peer)
        try:
            expected, bound, frames = exercise(uart, batches, fuel)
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
    check('ready stage scrub invoke wrapper', observed, expected)
    if observed[3] > bound:
        raise AssertionError('Invoke exceeded aggregate bound')
    print('ready stage scrub invoke wrapper:', *observed)
    return observed, frames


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
        measure(work, workload(), 1024)
        check_peak(*measure(work, peak_workload(), 256))


if __name__ == '__main__':
    main()
