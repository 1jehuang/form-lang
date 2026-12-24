#!/usr/bin/env python3
"""Cold process comparisons. Only pass already admitted Form Kernel binaries."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import resource
from statistics import median
import subprocess
from time import perf_counter_ns

ENV = {'PATH': '/usr/bin:/bin', 'LC_ALL': 'C', 'HOME': '/nonexistent'}


def python_files():
    lib = Path(subprocess.check_output(
        ['/usr/bin/python3', '-IBS', '-c', 'import sysconfig; print(sysconfig.get_path("stdlib"))'],
        env=ENV, stdin=subprocess.DEVNULL, timeout=5, text=True).strip())
    if lib.parent != Path('/usr/lib'):
        raise ValueError(lib)
    math = sorted((lib / 'lib-dynload').glob('math.*.so'))
    return [str(p) for p in math], [str(p) for root in (lib, lib / 'encodings') for p in sorted(root.glob('*.py'))]


def jobs():
    rows = [f'{i * 7919 % 10007:05d} event-{i % 97:02d}\n'.encode() for i in range(4096)]
    data = b''.join(rows)
    yield 'echo', ['/usr/bin/echo', 'ready'], b'', b'ready\n', [], []
    yield 'gzip', ['/usr/bin/gzip', '-nc'], data, None, [], []
    yield 'sort', ['/usr/bin/sort'], data, b''.join(sorted(rows)), [], []
    sql = ('WITH RECURSIVE t(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM t WHERE i<10000) '
           'SELECT i%8,count(*),sum(i) FROM t GROUP BY i%8 ORDER BY 1;')
    expected = ''.join(f'{k}|1250|{sum(range(k or 8, 10001, 8))}\n' for k in range(8))
    yield 'sqlite', ['/usr/bin/sqlite3', '-init', '/dev/null', '-batch', '-bail', ':memory:', sql], b'', expected.encode(), [], []
    code = 'print(sum(i*i%997 for i in range(100000)))'
    answer = sum(pow(i, 2, 997) for i in range(100000))
    yield 'python', ['/usr/bin/python3', '-IBS', '-c', code], b'', f'{answer}\n'.encode(), *python_files()
    seq = ' '.join(map(str, range(16)))
    loop = f'for i in {seq}; do /usr/bin/echo "$i" || exit 1; done'
    yield 'launch16', ['/usr/bin/sh', '-c', loop], b'', ('\n'.join(seq.split())+'\n').encode(), ['/usr/bin/echo'], []


def measure(job, runners, rounds):
    name, argv, data, expected, extra, files = job
    flags = ['--kvm', '--memory', '512', '--stdin', '--output-bytes', '1048576']
    for key, value in ENV.items():
        flags.extend(['--env', f'{key}={value}'])
    for path in [argv[0], *extra]:
        flags.extend(['--elf', path, path])
    for path in files:
        flags.extend(['--file', path, path])
    labels = list(runners)
    samples = {label: [] for label in labels}
    # This harness launches one process at a time. Count its reaped descendants,
    # including the VM child and its teardown, not just the waiting parent.
    cpu = {label: [] for label in labels}
    for i in range(rounds):
        start = i % len(labels)
        for label in labels[start:] + labels[:start]:
            binary = runners[label]
            cmd = [binary, *flags, '--', *argv] if binary else argv
            start_usage = resource.getrusage(resource.RUSAGE_CHILDREN)
            before = perf_counter_ns()
            proc = subprocess.run(cmd, input=data, capture_output=True, env=ENV, timeout=10)
            elapsed = perf_counter_ns() - before
            usage = resource.getrusage(resource.RUSAGE_CHILDREN)
            seconds = (usage.ru_utime - start_usage.ru_utime) + (usage.ru_stime - start_usage.ru_stime)
            cpu[label].append(round(seconds * 1e9))
            if proc.returncode or proc.stderr:
                raise RuntimeError(f'{name}/{label}: exit {proc.returncode}: {proc.stderr[:500]!r}')
            if expected is None:
                if gzip.decompress(proc.stdout) != data:
                    raise ValueError('invalid gzip round trip')
                expected = proc.stdout
            if proc.stdout != expected:
                raise ValueError(f'{name}/{label}: stdout mismatch at round {i+1}')
            samples[label].append(elapsed)
    return dict(name=name, argv=argv, stdin_bytes=len(data), stdout_bytes=len(expected),
                stdin_sha256=hashlib.sha256(data).hexdigest(), stdout_sha256=hashlib.sha256(expected).hexdigest(),
                cpu_ns=cpu, median_cpu_ns={k: median(v) for k, v in cpu.items()},
                ns=samples, median_ns={k: median(v) for k, v in samples.items()},
                kernel_over={k: median(a/b for a, b in zip(samples['kernel'], v))
                             for k, v in samples.items() if k != 'kernel'})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', required=True, type=Path)
    parser.add_argument('--baseline', type=Path)
    parser.add_argument('--rounds', type=int, default=7)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error('--rounds must be positive')
    runners = {'native': None, 'kernel': str(args.kernel.resolve(strict=True))}
    if args.baseline:
        runners['baseline'] = str(args.baseline.resolve(strict=True))
    print(json.dumps(dict(runners=runners, rounds=args.rounds, memory_mib=512,
                          timing='Wall ns from spawn through pipe IO and exit including loader, guest staging and KVM boot. CPU ns includes reaped children. Host caches uncontrolled. Round order rotates left. Ratios are medians of paired ratios.',
                          workloads=[measure(job, runners, args.rounds) for job in jobs()])))


if __name__ == '__main__':
    main()
