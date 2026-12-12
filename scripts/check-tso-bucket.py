#!/usr/bin/env python3
"""Check the lifted loops in FormLang.Sys.TsoBucketCode against a full HAL object.

Run from anywhere: scripts/check-tso-bucket.py [path/to/rust-kernel]
Requires lake, GNU binutils, stable rustc with x86_64-unknown-none and cached
Cargo dependencies (the same release build as check-tso-retry.py).
Snapshot: rust-kernel 5f8feb9a638e, rustc 1.99.1 (58cf8f9c3). No stub
modules. Checks standalone methods and the BIOS inlined pay_debt loops.
"""
import argparse
import os
from pathlib import Path
import re
import runpy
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


def linked(kernel):
    os.environ['FRAMEKERNEL'] = str(kernel)
    retry = runpy.run_path(str(ROOT / 'scripts/check-tso-retry.py'))
    elf = retry['build']()
    output = retry['output']
    symbols = output('nm', '-SC', elf).splitlines()

    def symbol(name):
        [(addr, size)] = [(int(a, 16), int(n, 16)) for line in symbols
                          if len(fields := line.split(None, 3)) == 4
                          for a, n, _, label in [fields] if label == 'hal::ipi_quota::' + name]
        return addr, size

    base, size = symbol('pay_debt')
    bucket, width = symbol('BUCKET')
    if width != 32 or size < 0x1a8:
        raise SystemExit('unexpected BIOS symbol size')
    start = base + 0xcf
    dump = output('objdump', '-wd', f'--start-address={start}',
                  f'--stop-address={base + 0x1a8}', elf)
    raw = bytearray()
    for pc, data in re.findall(r'^\s*([0-9a-f]+):\t([0-9a-f ]+)\t', dump, re.M):
        if int(pc, 16) != start + len(raw):
            raise SystemExit('noncontiguous pay_debt disassembly')
        raw.extend(bytes.fromhex(data))
    if len(raw) != 0x1a8 - 0xcf:
        raise SystemExit('truncated pay_debt disassembly')
    checks = ['open Bios', 'set_option maxRecDepth 4096', 'set_option maxHeartbeats 4000000',
              f'def code : Bytes := {list(raw)}',
              f'theorem accepted : accept {base} {bucket} code = true := by decide +kernel',
              '#check certificate accepted']
    for off in [0x115, 0x11a, 0x122, 0x183, 0x1a7]:
        i = off - 0xcf
        checks.append(f'example : accept {base} {bucket} (code.set {i} {raw[i] ^ 1}) = false '
                      ':= by decide +kernel')
    print(f'BIOS pay_debt +0xcf..+0x1a8 at {start:#x}, BUCKET at {bucket:#x}', flush=True)
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', nargs='?', type=Path,
                        default=os.getenv('FRAMEKERNEL', ROOT.parent / 'rust-kernel'))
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
    checks.extend(linked(src.parents[2]))
    subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=ROOT, check=True,
                   text=True, input='\n'.join(checks) + '\n')
    print(f'{TARGET}: HAL refill_at {len(refill)} B, try_take {len(take)} B matched; '
          'lost-retry Rust mutant and 4 object mutants rejected, BIOS matched and 5 mutants rejected')


if __name__ == '__main__':
    main()
