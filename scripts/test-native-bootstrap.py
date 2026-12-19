#!/usr/bin/env python3
"""Run non-self and negative controls on the actual second rebuilt compiler."""
from pathlib import Path
import subprocess
import sys
import tempfile
import os

ROOT = Path(__file__).resolve().parents[1]


def main(compiler, probes):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as work:
        path = Path(work)
        output, src = path/'out', path/'input'
        cmd = [sys.executable, ROOT/'scripts/native-build.py', src, output, compiler, '--unverified']
        for name in ('empty', 'constants', 'branches', 'loop', 'registers'):
            src.write_bytes((probes/(name+'.txt')).read_bytes())
            subprocess.run(cmd, check=True, timeout=30)
            if output.read_bytes() != (probes/(name+'.elf')).read_bytes():
                raise ValueError(f'native byte disagreement: {name}')
        # Exercise the actual precommit guard, not just the later shell cmp.
        reference = path/'reference.elf'
        altered = bytearray(output.read_bytes())
        altered[-1] ^= 1
        reference.write_bytes(altered)
        output.write_bytes(b'prior')
        mismatch = subprocess.run([*cmd, '--reference', reference], capture_output=True, timeout=30)
        if (mismatch.returncode != 1 or output.read_bytes() != b'prior' or
                mismatch.stderr.strip() != b'artifact differs from bootstrap reference'):
            raise ValueError(f'failed bootstrap comparison: {mismatch.stderr!r}')
        # Reject both directions just outside B reach, malformed source,
        # unsupported register/subword and noncanonical or invalid jump targets.
        cases = [b'A 1 6 0 0 2', b'A 1 7 1 1 0', b'A 1 7 0 18446744073709551615 0',
                 b'S F L 27 0', b'A 1 8 0 1 0', b'A 1 9 0 1 2', b'W 27 F', b'L 0 18446744073709551616',
                 b'F F', b'S F', b'A 1 6 0 1 0', b'A 1 5 0 0 1', b'A 0\x00F', b'F' + b' '*131072,
                 b'A 1024 6 0 0 1024' + b' 5 0 0 0'*1023,
                 b'A 1026' + b' 5 0 0 0'*1025 + b' 6 0 1 1025']
        for case in cases:
            output.write_bytes(b'prior')
            src.write_bytes(case)
            result = subprocess.run(cmd, capture_output=True, timeout=30)
            if (result.returncode != 1 or output.read_bytes() != b'prior' or
                    result.stderr.strip() not in (b'invalid compiler output cursor',
                                                  b'invalid compiler text span',
                                                  b'native compiler rejected program')):
                raise ValueError(f'failed rejection: {case[:50]!r}, {result.stderr!r}')
        src.write_bytes(b'\xff'*131071 + b'F')
        subprocess.run(cmd, check=True, timeout=30)
        if output.read_bytes()[0x5000:] != bytes.fromhex('7300001273000000'):
            raise ValueError('wrong image for maximal byte span')
        print(f'PASS: 5 reference ELFs, maximum span and {len(cases)} native rejection controls')


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
