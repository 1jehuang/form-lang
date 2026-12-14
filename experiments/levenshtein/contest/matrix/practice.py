"""Compare trusted local binaries on public practice only, one process per sample."""
import argparse
import hashlib
from pathlib import Path
from statistics import median
import socket
import subprocess as sp
import sys
import tempfile
from time import perf_counter_ns


def measure(exe, data):
    # A small pipe may deliver only 8192 bytes to the single v3 read.
    sender, receiver = socket.socketpair()
    with sender, receiver, sp.Popen([exe], stdin=receiver, stdout=sp.PIPE, stderr=sp.PIPE) as p:
        receiver.close()
        if p.stdout.readline(7) != b'READY\n':
            raise ValueError(f'{exe}: missing READY')
        start = perf_counter_ns()
        sender.sendall(data)
        sender.shutdown(socket.SHUT_WR)
        result = p.stdout.read(2556 * 4)
        elapsed = perf_counter_ns() - start
        if len(result) != 2556 * 4 or p.stdout.read(1) or p.wait():
            raise ValueError(f'{exe}: invalid output or exit')
        return result, elapsed, p.stderr.read()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--public', type=Path, default=Path.home() / 'jcode-website/public/benchmarks/levenshtein')
    parser.add_argument('--runs', type=int, default=5)
    args = parser.parse_args()
    data = sp.check_output([sys.executable, args.public / 'cases.py', 'matrix'])
    if len(data) != 9979:
        raise ValueError('expected 9979 practice bytes')
    print('practice sha256', hashlib.sha256(data).hexdigest())
    samples = []
    with tempfile.TemporaryDirectory() as tmp:
        ref = Path(tmp) / 'reference'
        sp.run(['g++', '-std=c++17', '-O3', args.public / 'reference.cpp', '-o', ref], check=True)
        for _ in range(args.runs):
            expected, baseline, _ = measure(ref, data)
            got, full, internal = measure(args.binary.resolve(), data)
            if got != expected:
                raise ValueError('distance mismatch')
            samples.append((baseline, full, int(internal)))
    baseline, full, internal = (median(col) / 1e6 for col in zip(*samples))
    print(f'{args.runs} runs checked, median ms: reference {baseline:.3f}, '
          f'Form {full:.3f}, internal {internal:.3f}, full speedup {baseline/full:.2f}x')


if __name__ == '__main__':
    main()
