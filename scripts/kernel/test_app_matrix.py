"""Compare GNU coreutils subprocess transcripts on Linux and Form Kernel KVM."""
import argparse
from collections import Counter
from itertools import zip_longest
from pathlib import Path
import re
import subprocess
import tempfile

from test_differential import ENV, PYTHON, TOOLS, bindings

# Each column is an argv suffix, not a shell command.
OPTIONS = {
    'sort': '-u|-nr|-t: -k2,2n|-f', 'wc': '-l|-wc|-L|-m',
    'cat': '-n|-A|-bs|-v', 'cut': '-d: -f2|-b2-5|-c1,3|-f0',
    'head': '-n2|-c7|-n-1|-cx', 'tail': '-n1|-c+3|-n+2|-nx',
    'uniq': '-c|-di|-u|-w2', 'tr': 'a-z A-Z|-s a|-d :|z-a X',
    'fold': '-w3|-sw7|-bw9|-wx', 'paste': '-s|-d: - -|-sd,|- - -',
    'expand': '-t2|-it4|-t3,9|-t0', 'unexpand': '-a|-t2|-t4|-t0',
    'base64': '-w0|-w8|-d|-di', 'base32': '-w0|-w16|-d|-di',
    'od': '-An -tx1|-An -c|-An -tu2|-An -N5',
    'cksum': '|-a crc|-a bsd|-a sysv',
}
INPUTS = [b'', b'\n', b'aa:3\naa:3\nAA:2\n', b'\t  a\tb\n', b'        x',
          b'\0z\xff\n', b'YQ==\n', b'MY======', b'1234', bytes(range(64)),
          'caf\u00e9\r\n'.encode(), b'a::b\n\n\nend'] + [
    (f'z:{n}\na:{-n}\nz:{n}\n' + 'a' * n).encode() for n in (1, 7, 31, 127)] + [
    b'\n\n', b'     \t  \t\n', b'aa\tbb\nAa\tbb', b'\x7f\x1b\b\n', b'--:0\r\n',
    b'a:-0001\nb:1.25\na:-2\n', b'x:y:z\nX:Y:Z\n', b'x\0\0y\0', b'a\v\fb',
    b'Zm9vYmFy\n', b'MZXW6YTBOI======\n', bytes(range(255, -1, -1)),
    *[b'x' * n + b':end\n' for n in (63, 255, 511, 1023)]]
PAYLOAD = r'''
import subprocess
for tool, options in matrix.items():
    for flags in options.split('|'):
        for data in inputs:
            p = subprocess.run(['/usr/bin/'+tool, *flags.split()], input=data,
                               capture_output=True, env={'LC_ALL':'C'})
            print(repr((p.returncode, p.stdout, p.stderr)))
'''


def compare(jobs, linux, guest):
    errors = 0
    for job, expected, actual in zip_longest(jobs, linux, guest):
        if job is None or expected is None or expected != actual:
            print(f'{job!r}: Linux={expected!r} KVM={actual!r}')
            errors += 1
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path, default=Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel')
    kernel = parser.parse_args().kernel.resolve()
    graph = list(bindings())
    for tool in sorted(OPTIONS.keys() - set(TOOLS)):
        graph.extend(['--elf', '/usr/bin/'+tool, '/usr/bin/'+tool])
    # Limit cumulative allocations and guest time independently for each batch.
    batches = [INPUTS[i:i+8] for i in range(0, len(INPUTS), 8)]
    jobs = [(tool, flags, data) for batch in batches for tool, options in OPTIONS.items()
            for flags in options.split('|') for data in batch]
    if len(set(jobs)) != len(jobs) or len(jobs) < 2000:
        raise RuntimeError('insufficient distinct jobs')
    with tempfile.TemporaryDirectory() as cwd:
        def run(args):
            p = subprocess.run(args, cwd=cwd, env=ENV, stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=55)
            if p.returncode or p.stderr:
                raise RuntimeError((p.returncode, p.stdout[-500:], p.stderr))
            return p.stdout

        def command(inputs):
            return [PYTHON, '-IBSu', '-c', f'matrix={OPTIONS!r}\ninputs={inputs!r}\n'+PAYLOAD]

        vm = [kernel, '--kvm', '--memory', '512', '--wall-ms', '50000',
              '--output-bytes', '33554432', *graph]
        linux, guest = [], []
        for inputs in batches:
            cmd = command(inputs)
            linux.extend(run(cmd).splitlines())
            guest.extend(run([*vm, '--', *cmd]).splitlines())
        errors = compare(jobs, linux, guest)
        # Trace interleaves with stdout, so sample every argv separately from comparison.
        trace = run([*vm, '--trace', '--', *command([INPUTS[2]])])
        calls = Counter(int(n, 16) for n in re.findall(rb'sys (0x\w+) .*?=0xffffffffffffffda ', trace))
        if b'Form Kernel: exit 0x0' not in trace or sum(calls.values()) != trace.count(b'=0xffffffffffffffda '):
            raise RuntimeError('incomplete syscall trace')
        print('ENOSYS by syscall number (64-job sample including Python):', dict(calls))
        # Matching output used to hide a clone3 -> clone fallback on every job.
        # Some libc versions call clone directly; do not require a specific count.
        if calls[435]:
            raise RuntimeError('unexpected clone3 fallback in the subprocess trace')
    print(f'{len(jobs)} jobs, {len(OPTIONS)} tools, {errors} mismatches')
    return bool(errors)


if __name__ == '__main__':
    raise SystemExit(main())
