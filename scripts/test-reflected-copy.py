#!/usr/bin/env python3
"""Check the native copy chain, then observe the published RV64 bytes in QEMU."""
from contextlib import redirect_stdout
import importlib
import io
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from unittest.mock import patch

from elf_prefix_oracle import check_prefix
from rv64_guest import halted

native = importlib.import_module('native-build')
ROOT = native.ROOT
SOURCE = ROOT/'FormLang/ReflectedCopy.form'
ROWS = struct.pack('<8Q', 0, 2, 0, 0, 1, 1, 0, 2)
PAYLOAD = bytes.fromhex('93 03 00 00 33 83 72 00 73 00 00 00')


def build(command, source, dest, kind='elf', *, reject=None):
    result = subprocess.run([*command, '--kind', kind, source, dest], text=True,
                            capture_output=True, timeout=120)
    if reject:
        if result.returncode != 1 or reject not in result.stderr:
            raise AssertionError((command, kind, result.returncode, result.stderr))
        return
    if result.returncode:
        raise AssertionError((command, kind, result.returncode, result.stderr))
    if source == SOURCE:
        for name in ('reflected_source', 'reflected_syntax', 'reflected_payload', 'reflected_chain',
                     'reflected_world', 'reflected_publish', 'reflected_fresh', 'reflected_build',
                     'reflected_rows', 'reflected_binary', 'reflected_copy'):
            if f'checked {name} by term\n' not in result.stdout:
                raise AssertionError(f'{command} skipped {name}')
    return dest.read_bytes()


def observe(elf, src, dst, scratch):
    # No debugger writes or changes to the image. At each of the three
    # PCs record the state BEFORE the instruction, including at ECALL.
    blob = elf.read_bytes()
    check_prefix(blob)
    if not blob.endswith(PAYLOAD):
        raise AssertionError('wrong copy suffix')
    pc = 0x80004000 + len(blob) - 0x5000 - len(PAYLOAD)
    with tempfile.TemporaryDirectory(dir=elf.parent) as tmp:
        work = Path(tmp)
        log = work/'cpu.log'
        flags = ['-accel', 'tcg,one-insn-per-tb=on', '-d', 'cpu', '-dfilter',
                 f'{pc:#x}+{len(PAYLOAD):#x}', '-D', str(log)]
        with halted(elf, work, flags) as dump:
            if dump(pc, len(PAYLOAD), 'text') != PAYLOAD:
                raise AssertionError('loaded instruction bytes differ from the published payload')
        trace = log.read_text()
    addresses = [int(i, 16) for i in re.findall(r'(?m)^\s*pc\s+([0-9a-fA-F]+)\s*$', trace)]
    if addresses != [pc, pc+4, pc+8]:
        raise AssertionError(f'unexpected copy trace: {addresses}')
    known = {0: [0]*3, 5: [src]*3, 6: [dst, dst, src], 7: [scratch, 0, 0]}
    for reg in range(32):
        values = [int(v, 16) for v in re.findall(rf'\bx{reg}/\S+\s+([0-9a-fA-F]+)', trace)]
        if len(values) != 3:
            raise AssertionError(f'incomplete x{reg} trace: {values}')
        expected = known.get(reg, [values[0]]*3)
        if values != expected:
            raise AssertionError((reg, values, expected))


def changed_payload(compiler, output):
    # Change just the ADD destination bit in the *candidate* at the
    # reference emitter boundary. Keep the normalized source and ISA,
    # and run the actual RV64 parser, checker and publication decision.
    compile_snapshot = native.compile_snapshot
    changes = []

    def change(*args, **kwargs):
        blob, rows, payload = compile_snapshot(*args, **kwargs)
        if rows == ROWS and payload == PAYLOAD:
            changes.append(True)
            altered = bytearray(blob)
            altered[0x5004] ^= 0x80
            blob = bytes(altered)
            payload = blob[0x5000:]
        return blob, rows, payload

    with patch.object(native, 'compile_snapshot', change), redirect_stdout(io.StringIO()):
        try:
            native.build(SOURCE, output, compiler, 'elf')
        except ValueError as err:
            if str(err) != 'declaration reflected_payload failed type checking' or len(changes) != 1:
                raise
        else:
            raise AssertionError('published a modified RV64 instruction')


def check(tmp, compiler):
    linux = [ROOT/'form']
    guest = [sys.executable, ROOT/'scripts/native-build.py', '--rv64-seed', compiler]
    dest = tmp/'copy.elf'
    blob = build(linux, SOURCE, dest)
    if blob[0x5000:] != PAYLOAD or build(guest, SOURCE, tmp/'guest.elf') != blob:
        raise AssertionError('entire host and RV64 ELF candidates must agree')
    for kind, expected in [('form', ROWS), ('serialized', struct.pack('<2Q', 4, 2) + ROWS)]:
        if build(linux, SOURCE, tmp/kind, kind) != expected:
            raise AssertionError(f'incorrect {kind} output')
    observe(dest, 0, 0, 0)

    # Execute the identical final three instructions with a full-width
    # source and deliberately different destination and scratch values.
    src = tmp/'warm.form'
    src.write_text('registers src dst\nsrc = 18446744073709551615\ndst = 3 + 4\ndst = src\n')
    build(linux, src, tmp/'warm.elf')
    observe(tmp/'warm.elf', 2**64 - 1, 7, 3)
    print('PASS: checked native copy, identical ELF and reference prefix, QEMU cold and primed 32-register traces')

    # Same emitted code, different spelling. Reopening stale snapshots
    # or reflecting already assembled Sys would miss this disagreement.
    before = dest.stat()
    for path in SOURCE.parent.glob('*.form'):
        shutil.copyfile(path, tmp/path.name)
    renamed = tmp/SOURCE.name
    renamed.write_text(SOURCE.read_text().replace('registers src dst\ndst = src',
                                                 'registers arg dst\ndst = arg'))
    build(linux, renamed, dest, reject='reflected_source failed type checking')
    if not os.path.samestat(before, dest.stat()) or dest.read_bytes() != blob:
        raise AssertionError('stale source replaced the output')

    # Isolate the payload obligation. A stale source or image proof must
    # not be the reason this fails, even for output modes other than ELF.
    probe = tmp/'PayloadProbe.form'
    text = ('import ByteFold\nimport RvCopyPayload\nregisters src dst\ndst = src\n'
            'def actual : HBytes := foldBytes @payload\n'
            'theorem exact_payload : HEq rvCopyBytes actual by term hRefl rvCopyBytes\n')
    probe.write_text(text)
    if build(linux, probe, tmp/'probe.elf') != blob:
        raise AssertionError('the standalone payload proof changed the output')
    probe.write_text(text.replace('dst = src', 'dst = dst'))
    for kind in ('elf', 'serialized', 'form'):
        build(linux, probe, dest, kind, reject='exact_payload failed type checking')
        if not os.path.samestat(before, dest.stat()) or dest.read_bytes() != blob:
            raise AssertionError(f'stale {kind} payload proof replaced the output')
    changed_payload(compiler, dest)
    if not os.path.samestat(before, dest.stat()) or dest.read_bytes() != blob:
        raise AssertionError('bad payload replaced the output')
    print('PASS: stale spelling, stale payload in all modes and one-bit candidate fault each blocked publication')


if __name__ == '__main__':
    seed = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'bootstrap/native.elf'
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as scratch:
        check(Path(scratch).resolve(), seed)
