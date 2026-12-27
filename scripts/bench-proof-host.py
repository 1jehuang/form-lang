#!/usr/bin/env python3
"""Measure two trusted Form hosts on the same proof sources. Not a release gate."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import resource
from statistics import median
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DEFAULTS = ('ResultSum', 'BoundLoop', 'X64Proof', 'X64AbiW', 'KServicePump', 'KResetCheck',
            'KPrintDecN', 'KPacket', 'RamModel', 'ValWF', 'ProgramVisitBound')


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def run(host, source, check):
    # A new cwd rules out a .form-cache hit. Use the same relative output
    # name for both compilers so we can compare the entire report verbatim.
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        args = ['--check', source] if check else ['--proof-frame', source, 'proof.bin']
        start = child_cpu()
        result = subprocess.run([host, *args], cwd=work, env={'PATH': ''},
                                capture_output=True, timeout=300)
        cpu = child_cpu() - start
        if result.returncode or result.stderr or not result.stdout.startswith(b'checked '):
            raise SystemExit(f'{host} on {source}: exit {result.returncode}, '
                             f'{(result.stdout + result.stderr)[-500:]!r}')
        frame = b''
        if not check:
            frame = (Path(work) / 'proof.bin').read_bytes()
            actions = int.from_bytes(frame[:8], 'little')
            if not actions or len(frame) != 8 + actions * 16:
                raise SystemExit(f'{host} on {source}: invalid proof frame')
        return cpu, (result.stdout, frame)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline', type=Path, required=True)
    parser.add_argument('--host', type=Path, default=ROOT / 'form')
    parser.add_argument('--rounds', type=int, default=3)
    parser.add_argument('--check', action='store_true', help='compare --check reports without frames')
    parser.add_argument('sources', nargs='*', type=Path, help='proof roots (default: 11 library roots)')
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error('--rounds must be positive')
    hosts = [p.resolve(strict=True) for p in (args.baseline, args.host)]
    sources = args.sources or [ROOT / 'FormLang' / f'{name}.form' for name in DEFAULTS]
    for host in hosts:
        print(sha256(host.read_bytes()).hexdigest(), host)
    print(f'Median CPU seconds (user + system, {args.rounds} rounds), baseline then host', flush=True)
    totals = [0.0, 0.0]
    for index, path in enumerate(sources):
        source = path.resolve(strict=True)
        expected = None
        samples = [[], []]
        for i in range(args.rounds):
            for j in ((0, 1) if (index + i) % 2 == 0 else (1, 0)):
                seconds, output = run(hosts[j], source, args.check)
                if expected is None:
                    expected = output
                if output != expected:
                    kind = 'report' if output[0] != expected[0] else 'proof frame'
                    raise SystemExit(f'{source}: {kind} differs in round {i + 1} on {hosts[j]}')
                samples[j].append(seconds)
        before, after = map(median, samples)
        totals[0] += before
        totals[1] += after
        print(f'{before:8.4f} {after:8.4f}  {source}', flush=True)
    evidence = 'reports' if args.check else 'reports and proof frames'
    change = f' ({totals[1] / totals[0] - 1:+.2%})' if totals[0] else ''
    print(f'{totals[0]:8.4f} {totals[1]:8.4f}  Sum of medians{change}, identical {evidence}')


if __name__ == '__main__':
    try:
        main()
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise SystemExit(f'bench-proof-host: {exc}')
