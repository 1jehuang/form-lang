#!/usr/bin/env python3
"""Check the lifted loops in FormLang.Sys.TsoBucketCode against a full HAL object.

Run from anywhere: scripts/check-tso-bucket.py [path/to/rust-kernel]
Requires lake, GNU objdump and rustc with target x86_64-unknown-none.
Snapshot: rust-kernel 5f8feb9a638e, rustc 1.99.1 (58cf8f9c3). No stub
modules. This checks standalone public methods, NOT callers' inlined copies.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TARGET = 'x86_64-unknown-none'
MODULE = 'FormLang.Sys.TsoBucketCode'


def compile_hal(src, obj):
    subprocess.run(['rustc', '--crate-name', 'hal', '--edition=2024', '-O',
                    '-Awarnings', '-Cpanic=abort', '-Ccodegen-units=1',
                    '--target', TARGET, '--crate-type', 'lib', '--emit=obj',
                    '-o', obj, src / 'lib.rs'], check=True)


def method(obj, name, expected_relocs=None):
    def dump(*flags):
        return subprocess.check_output(['objdump', *flags, obj], text=True,
                                       env=dict(os.environ, LC_ALL='C'))

    # Read the entire text section, including padding and branch displacements.
    headers = dump('-h')
    matches = re.findall(r'^\s*\d+\s+(\.text\.\S+10ipi_bucket\S+6Bucket' + name +
                         r')\s+([0-9a-f]+)\s+\S+\s+\S+\s+([0-9a-f]+)\s', headers, re.M)
    if len(matches) != 1:
        raise SystemExit(f'{name}: expected one HAL method section, got {matches}')
    section, size, offset = matches[0]
    if expected_relocs is not None:
        # Only unreachable period-zero panic setup and panic call may relocate.
        records = dump('-r', '-j', section)
        relocs = [(int(addr, 16), kind) for addr, kind in
                  re.findall(r'^([0-9a-f]+)\s+(\S+)', records, re.M)]
        if relocs != expected_relocs:
            raise SystemExit(f'{name}: unexpected relocation table: {records}')
    with obj.open('rb') as f:
        f.seek(int(offset, 16))
        data = f.read(int(size, 16))
    if len(data) != int(size, 16):
        raise SystemExit(f'{name}: truncated section')
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', nargs='?', type=Path,
                        default=os.getenv('RUST_KERNEL_DIR', ROOT.parent / 'rust-kernel'))
    src = parser.parse_args().kernel.resolve() / 'crates/hal/src'
    if not (src / 'ipi_bucket.rs').is_file():
        raise SystemExit(f'expected kernel sources in {src}')
    subprocess.run(['rustc', '-Vv'], check=True)
    subprocess.run(['lake', 'build', MODULE], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(dir=ROOT / '.lake') as tmp:
        obj = Path(tmp) / 'hal.o'
        compile_hal(src, obj)
        refill = method(obj, '9refill_at', [(0x1e, 'R_X86_64_PC32'), (0x24, 'R_X86_64_GOTPCREL')])
        take = method(obj, '8try_take', [])

        # Reintroduce loss of a contested claim in an isolated source copy.
        mutant = Path(tmp) / 'src'
        shutil.copytree(src, mutant)
        path = mutant / 'ipi_bucket.rs'
        text = path.read_text()
        retry = 'Err(v) => l = v,'
        if text.count(retry) != 1:
            raise SystemExit('claim loser mutation site changed')
        path.write_text(text.replace(retry, 'Err(_) => return,'))
        compile_hal(mutant, obj)
        give_up = method(obj, '9refill_at')

    # Lean kernel checks equality for both bodies, inequality for all mutants.
    checks = [f'import {MODULE}', 'open FormLang.Sys.Tso.Ipi.BucketCode']
    for body, data, pred in [('refillHex', refill, '='), ('takeHex', take, '='),
                             ('refillHex', give_up, '≠')]:
        checks.append(f'example : {body} {pred} "{data.hex()}" := by decide +kernel')
    for body, data, pc, old, new in [
            ('refillHex', refill, 0x45, 0xf0, 0x90),  # remove claim LOCK
            ('refillHex', refill, 0x4e, 0x74, 0x75),  # credit the loser
            ('refillHex', refill, 0x9f, 0x75, 0x74),  # repeat successful credit
            ('takeHex', take, 0x24, 0x75, 0x74)]:    # report stale success
        if data[pc:pc+1] != bytes([old]):
            raise SystemExit(f'{body}: opcode drift at {pc:#x}')
        bad = data[:pc] + bytes([new]) + data[pc+1:]
        checks.append(f'example : {body} ≠ "{bad.hex()}" := by decide +kernel')
    subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=ROOT, check=True,
                   text=True, input='\n'.join(checks) + '\n')
    print(f'{TARGET}: HAL refill_at {len(refill)} B, try_take {len(take)} B matched; '
          'lost-retry Rust mutant and 4 object mutants rejected')


if __name__ == '__main__':
    main()
