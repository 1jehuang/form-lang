"""Exercise the admitted ELFs, optionally in Form guests and in paired timing trials."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shlex
import statistics
import subprocess
import sys
import tempfile
import time

TEST = Path(__file__).resolve().parent
FIP = TEST.parent
BIN = FIP.parents[2] / '.lake/serverless'
GROUP = BIN / 'form-fip'
KERNEL = BIN / 'form-kernel'
INITIAL = '0b3132069396adb70975c90a63f1c0a232776c7f5e08912dfac4c554db2872bf'
LATE = '39c932a1fd8d8c5663f26417de0e2449eea52b9384e7e85fcf3d3591a94ad8f7'
ROT = bytes.maketrans(b'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz',
                      b'NOPQRSTUVWXYZABCDEFGHIJKLMnopqrstuvwxyzabcdefghijklm')
MASK = bytes.maketrans(b'0123456789', b'#' * 10)


def invoke(cmd, data=b'', expect=b'', status=0, *, file=None):
    """Check every timed sample. Do not count validation or building as runtime."""
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    p = subprocess.run(cmd, stdin=file, input=data if file is None else None,
                       capture_output=True, timeout=75)
    wall = time.perf_counter_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if p.returncode != status or p.stdout != expect or p.stderr:
        raise AssertionError((cmd, p.returncode, p.stderr[-500:], len(p.stdout),
                              p.stdout[:60], 'expected', status, len(expect), expect[:60]))
    cpu = after.ru_utime - before.ru_utime + after.ru_stime - before.ru_stime
    return wall, round(cpu * 1_000_000_000)


def guest(engine):
    return [KERNEL, '--' + engine, '--memory', '256']


def program(engine, image, *args):
    if engine == 'native':
        return [image, *args]
    return [*guest(engine), '--file', '/fip', image, '--stdin', '--', '/fip', *args]


def exercise(engine, work):
    total = 0

    def check(image, *args, **kwargs):
        nonlocal total
        invoke(program(engine, image, *args), **kwargs)
        total += 1

    body = bytes(range(256)) * 1025 + b'a9z\x00'
    check(GROUP)
    check(GROUP, 'stage', expect=b'0\n')
    check(GROUP, 'stage', 'stage', data=body, expect=b'7\n')
    check(GROUP, 'rot13', data=body, expect=body.translate(ROT))
    check(GROUP, 'lower', data=body, expect=body.lower())
    check(GROUP, 'relay', 'upper', 'rot13', 'rot13', 'mask', 'lower',
          data=body, expect=body.lower().translate(MASK))
    for n in (1, 9, 10, 65535, 65536, 65537, len(body)):
        check(GROUP, data=body[:n], expect=body[:n])
        check(GROUP, 'relay', 'stage', data=body[:n], expect=b'%d\n' % n)
    for args in (['Upper'], ['upp'], ['upperx'], ['/bin/sh'], ['relay'] * 7):
        check(GROUP, *args, data=b'no output', status=64)
    # The operator-selected alternative stage must change only the first byte
    # of the whole stream, not the first byte of each delivery.
    custom = work / 'custom/form-fip'
    for prefix in (b'a', b'z', b'Z', b'\x00', b'\xff'):
        data = prefix + b'a' * 140000
        check(custom, 'stage', data=data, expect=prefix.upper() + data[1:])
    check(custom, 'stage')
    # Public build, unmodified supervisor: the proof requires mediation,
    # not correct use of the API. EOF alone is legal; writing after sending
    # data must fault without changing the byte already owned by the sink.
    check(work / 'late/form-fip', 'stage')
    check(work / 'late/form-fip', 'stage', data=b'A', expect=b'A', status=1)
    check(work / 'scenario', expect=b'AB')   # bad write, restart, denial and fuel
    check(work / 'scenario', 'ping')         # exactly 200000 successful sends
    check(work / 'scenario', 'idle', 'control')
    if engine == 'native':
        # Pipes often yield short reads. Also exercise full 64 KiB reads.
        with tempfile.TemporaryFile() as f:
            f.write(body)
            f.seek(0)
            check(GROUP, 'upper', file=f, expect=body.upper())
        with open('/dev/full', 'wb') as full:
            p = subprocess.run([GROUP], input=b'x', stdout=full, timeout=10)
            if p.returncode != 1:
                raise AssertionError(('write failure', p.returncode))
    else:
        # Neither the shell nor cat has been admitted into the FIP group.
        cmd = [*guest(engine), '--file', '/fip', GROUP, '--elf', '/usr/bin/cat',
               '/usr/bin/cat', '--stdin', '--', '/bin/sh', '-ec',
               'cat | /fip upper mask | cat']
        invoke(cmd, body, body.upper().translate(MASK))
    print(f'{engine}: {total} image checks and I/O integration passed', file=sys.stderr)


def benchmark(engine, work, rounds):
    # All clocks are on the host. Time one whole job, including boot for KVM.
    scenario = work / 'scenario'
    process = work / 'process'
    page = work / 'page'

    def pipes(mode):
        if engine == 'native':
            return [process, mode, page]
        return [*guest(engine), '--file', '/pipe', process, '--file', '/page', page,
                '--stdin', '--', '/pipe', mode, '/page']

    def pipeline(split):
        exe = shlex.quote(str(GROUP)) if engine == 'native' else '/fip'
        command = (' | '.join(exe + ' ' + op for op in ('upper', 'mask', 'rot13'))
                   if split else exe + ' upper mask rot13')
        shell = ['/bin/sh', '-ec', command]
        if engine == 'native':
            return shell
        return [*guest(engine), '--file', '/fip', GROUP, '--stdin', '--', *shell]

    data = bytes(range(256)) * 4096
    expected = data.upper().translate(MASK).translate(ROT)
    invoke(pipes('fail'), status=1)  # corrupt the very last reply
    jobs = {
        'ping': (program(engine, scenario, 'ping'),),
        'idle': (program(engine, scenario, 'idle', 'control'),),
        'pipe_one': (pipes('single'),),
        'pipe_batch64': (pipes('batch'),),
        'pipe_idle': (pipes('idle'),),
        'together': (pipeline(False), data, expected),
        'separate': (pipeline(True), data, expected),
    }
    order = list(jobs)
    samples = {key: [] for key in order}
    for n in range(rounds + 1):
        for key in order:
            result = invoke(*jobs[key])
            if n:  # discard first complete warmup
                samples[key].append(result)
        order = order[1:] + order[:1]
    medians = {key: [statistics.median(field) for field in zip(*rows)]
               for key, rows in samples.items()}
    # Keep signed differences; a negative estimate is evidence of noise.
    paired = {}
    for name in ('ping', 'pipe_one', 'pipe_batch64'):
        control = 'idle' if name == 'ping' else 'pipe_idle'
        paired[name] = statistics.median((a[0] - b[0]) / 100000
                                         for a, b in zip(samples[name], samples[control]))
    return {'wall_and_child_cpu_ns': samples, 'medians_ns': medians,
            'median_paired_incr_wall_ns_per_round_trip': paired}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--kvm', action='store_true', help='also boot direct KVM')
    ap.add_argument('--tcg', action='store_true', help='also check, not time, QEMU TCG')
    ap.add_argument('--bench', metavar='ROUNDS', type=int, default=0,
                    help='print JSON timings; bind to one allowed CPU after checks')
    ap.add_argument('--cpu', type=int, help='select a specific allowed CPU for timings')
    args = ap.parse_args()
    if args.bench < 0 or (args.cpu is not None and not args.bench):
        ap.error('use --bench N with N positive for timing')
    engines = ['native'] + (['kvm'] if args.kvm else []) + (['tcg'] if args.tcg else [])
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for cmd in (['bash', TEST / 'fixture.sh', work],
                    ['bash', FIP / 'build.sh', work / 'custom', FIP / 'initial', INITIAL],
                    ['bash', FIP / 'build.sh', work / 'late', TEST / 'late-write', LATE]):
            subprocess.run(cmd, stdout=sys.stderr, check=True, timeout=180)
        for engine in engines:
            exercise(engine, work)
        if not args.bench:
            return
        subprocess.run(['cc', '-std=c11', '-Wall', '-Wextra', '-Werror', '-O2', '-static',
                        '-o', work / 'process', TEST / 'process.c'], check=True)
        (work / 'page').write_bytes(bytes(65535) + b'Z')
        cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
        os.sched_setaffinity(0, {cpu})
        artifacts = [GROUP, work / 'scenario', work / 'process']
        if args.kvm:
            artifacts += [KERNEL, KERNEL.with_suffix('.elf')]
        report = {'cpu': cpu, 'rounds': args.bench, 'guest_mib': 256,
                  'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in artifacts}}
        for engine in engines:
            if engine != 'tcg':
                report[engine] = benchmark(engine, work, args.bench)
        print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
