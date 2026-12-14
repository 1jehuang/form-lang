#!/usr/bin/env python3
"""Local practice only. Run trusted binaries and public generator code, without isolation."""

import argparse
from pathlib import Path
import random
import runpy
import signal
from statistics import geometric_mean, median
import struct
import subprocess
import tempfile
from time import perf_counter_ns

PUBLIC = Path.home() / 'jcode-website/public/benchmarks/levenshtein/v1'


def edges():
    rng = random.Random(20261214)
    yield b'', b''
    yield b'\0' * 4096, b'\xff' * 4096
    for n in (1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129,
              255, 256, 257, 511, 512, 513, 1023, 1024, 1025, 4095, 4096):
        a = rng.randbytes(n)
        i = rng.randrange(n)
        for b in (b'', a, a[:i] + a[i+1:], a[i:] + a[:i], rng.randbytes(65)):
            yield a, b
            yield b, a
    # Exercise both sides of the bounded wavefront cutoff after trimming.
    for edits in range(2, 13):
        for n in (80, 128, 257, 1024):
            a = rng.randbytes(n)
            b = bytearray(a)
            for j in range(edits):
                b[j * (n-1) // (edits-1)] ^= 1
            yield a, bytes(b)
            yield a, b"!" + bytes(b) + b"?"
    for _ in range(256):
        yield rng.randbytes(rng.randrange(300)), rng.randbytes(rng.randrange(300))


def timeout(*_):
    raise TimeoutError('batch exceeded 10 seconds')


def measure(exe, data, size):
    with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        signal.alarm(10)
        try:
            if p.stdout.readline(7) != b'READY\n':
                raise ValueError(f'{exe}: expected READY line')
            start = perf_counter_ns()
            p.stdin.write(data)
            p.stdin.close()
            output = p.stdout.read(size)
            elapsed = perf_counter_ns() - start
            # EOF and successful exit are required but outside the timed interval.
            if len(output) != size or p.stdout.read(1):
                raise ValueError(f'{exe}: expected exactly {size} result bytes')
            if p.wait():
                raise ValueError(f'{exe}: exit code {p.returncode}')
            return output, elapsed
        finally:
            signal.alarm(0)
            if p.poll() is None:
                p.kill()


def compare(reference, solution, data, count):
    expected, ref_ns = measure(reference, data, count * 4)
    actual, sol_ns = measure(solution, data, count * 4)
    if actual != expected:
        i = next(i for i in range(count) if actual[4*i:4*i+4] != expected[4*i:4*i+4])
        want, = struct.unpack_from('<I', expected, 4*i)
        got, = struct.unpack_from('<I', actual, 4*i)
        raise ValueError(f'pair {i} (zero-based): expected {want}, got {got}')
    return ref_ns, sol_ns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solution', type=Path)
    parser.add_argument('--public-dir', type=Path, default=PUBLIC)
    parser.add_argument('--runs', type=int, default=3)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    signal.signal(signal.SIGALRM, timeout)
    public = args.public_dir.expanduser()
    cases = runpy.run_path(str(public / 'cases.py'))
    solution = args.solution.expanduser().resolve()
    with tempfile.TemporaryDirectory() as tmp:
        reference = Path(tmp) / 'reference'
        subprocess.run(['g++', '-std=c++17', '-O3', public / 'reference.cpp',
                        '-o', reference], check=True)
        batch = list(edges())
        compare(reference, solution, cases['encode'](batch), len(batch))
        print(f'{len(batch)} differential edge pairs passed (unscored)')
        print('practice     median ref    median sol   median speedup')
        scores = []
        for category in cases['COUNTS']:
            batch = list(cases['pairs'](cases['PRACTICE'], 'practice', category))
            data = cases['encode'](batch)
            try:
                times = [compare(reference, solution, data, len(batch)) for _ in range(args.runs)]
            except (ValueError, OSError) as exc:
                raise SystemExit(f'{category}: {exc}') from exc
            refs, sols = zip(*times)
            score = median(refs) / median(sols)
            scores.append(score)
            print(f'{category:11} {median(refs)/1e6:9.3f} ms  {median(sols)/1e6:9.3f} ms  {score:10.3f}x')
        print(f'Practice geomean: {geometric_mean(scores):.3f}x')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc)) from exc
