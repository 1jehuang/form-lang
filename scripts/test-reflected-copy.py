#!/usr/bin/env python3
"""Check the live named copy and Sys ADD, then observe their RV64 bytes in QEMU."""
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
ADD = ROOT/'FormLang/ReflectedSys.form'
ADD_ROWS = struct.pack('<4Q', 1, 1, 0, 0)
ADD_PAYLOAD = bytes.fromhex('33 83 52 00 73 00 00 00')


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
    if source == ADD:
        for name in ('add_source', 'add_parse', 'add_checked', 'add_image', 'add_bytes',
                     'add_length', 'add_first', 'add_stop', 'twice_retire', 'add_retire'):
            if f'checked {name} by term\n' not in result.stdout:
                raise AssertionError(f'{command} skipped {name}')
    return dest.read_bytes()


def observe(elf, payload, known):
    # No debugger writes or changes to the image. At each of the suffix
    # PCs record the state BEFORE the instruction, including at ECALL.
    blob = elf.read_bytes()
    check_prefix(blob)
    if not blob.endswith(payload):
        raise AssertionError('wrong payload suffix')
    pc = 0x80004000 + len(blob) - 0x5000 - len(payload)
    with tempfile.TemporaryDirectory(dir=elf.parent) as tmp:
        work = Path(tmp)
        log = work/'cpu.log'
        flags = ['-accel', 'tcg,one-insn-per-tb=on', '-d', 'cpu', '-dfilter',
                 f'{pc:#x}+{len(payload):#x}', '-D', str(log)]
        with halted(elf, work, flags) as dump:
            if dump(pc, len(payload), 'text') != payload:
                raise AssertionError('loaded instruction bytes differ from the published payload')
        trace = log.read_text()
    addresses = [int(i, 16) for i in re.findall(r'(?m)^\s*pc\s+([0-9a-fA-F]+)\s*$', trace)]
    if addresses != list(range(pc, pc + len(payload), 4)):
        raise AssertionError(f'unexpected straight-line trace: {addresses}')
    known = {0: [0]*len(addresses), **known}
    for reg in range(32):
        values = [int(v, 16) for v in re.findall(rf'\bx{reg}/\S+\s+([0-9a-fA-F]+)', trace)]
        if len(values) != len(addresses):
            raise AssertionError(f'incomplete x{reg} trace: {values}')
        expected = known.get(reg, [values[0]]*len(addresses))
        if values != expected:
            raise AssertionError((reg, values, expected))


def changed_payload(compiler, output, source, expected_rows, expected_payload, replacement, theorem):
    # Change only the candidate at the emitter boundary. Keep the normalized
    # source and ISA, and run the actual RV64 parser, checker and publisher.
    compile_snapshot = native.compile_snapshot
    changes = []

    def change(*args, **kwargs):
        blob, rows, payload = compile_snapshot(*args, **kwargs)
        if rows == expected_rows and payload == expected_payload:
            changes.append(True)
            blob = blob[:0x5000] + replacement
            payload = replacement
        return blob, rows, payload

    with patch.object(native, 'compile_snapshot', change), redirect_stdout(io.StringIO()):
        try:
            native.build(source, output, compiler, 'elf')
        except ValueError as err:
            if str(err) != f'declaration {theorem} failed type checking' or len(changes) != 1:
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
    observe(dest, PAYLOAD, {5: [0]*3, 6: [0]*3, 7: [0]*3})

    # Execute the identical final three instructions with a full-width
    # source and deliberately different destination and scratch values.
    src = tmp/'warm.form'
    src.write_text('registers src dst\nsrc = 18446744073709551615\ndst = 3 + 4\ndst = src\n')
    build([*linux, '--unverified'], src, tmp/'warm.elf')
    high = 2**64 - 1
    observe(tmp/'warm.elf', PAYLOAD, {5: [high]*3, 6: [7, 7, high], 7: [3, 0, 0]})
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
    if build([*linux, '--unverified'], probe, tmp/'probe.elf') != blob:
        raise AssertionError('the standalone payload proof changed the output')
    probe.write_text(text.replace('dst = src', 'dst = dst'))
    for kind in ('elf', 'serialized', 'form'):
        build([*linux, '--unverified'], probe, dest, kind, reject='exact_payload failed type checking')
        if not os.path.samestat(before, dest.stat()) or dest.read_bytes() != blob:
            raise AssertionError(f'stale {kind} payload proof replaced the output')
    altered = bytearray(PAYLOAD)
    altered[4] ^= 0x80  # flip one bit of the ADD destination
    changed_payload(compiler, dest, SOURCE, ROWS, PAYLOAD, bytes(altered), 'reflected_payload')
    if not os.path.samestat(before, dest.stat()) or dest.read_bytes() != blob:
        raise AssertionError('bad payload replaced the output')
    print('PASS: stale spelling, stale payload in all modes and one-bit candidate fault each blocked publication')

    dest = tmp/'add.elf'
    blob = build(linux, ADD, dest)
    if blob[0x5000:] != ADD_PAYLOAD or build(guest, ADD, tmp/'guest-add.elf') != blob:
        raise AssertionError('the published ADD images disagree')
    if build(linux, ADD, tmp/'add.bin', 'form') != ADD_ROWS:
        raise AssertionError('expected one explicit Form ADD record')
    observe(dest, ADD_PAYLOAD, {5: [0, 0], 6: [0, 0]})
    value = 2**63 - 1  # largest input for which doubling fits the proof's word bound
    src.write_text(f'S L 0 {value} S L 1 7 P 1 0 0\n')
    build([*linux, '--unverified'], src, tmp/'warm-add.elf')
    observe(tmp/'warm-add.elf', ADD_PAYLOAD, {5: [value]*2, 6: [7, 2*value]})
    before = dest.stat()
    # SLLI x6,x5,1 gives the same result and length but is not the requested ADD.
    shift = bytes.fromhex('13 93 12 00') + ADD_PAYLOAD[4:]
    changed_payload(compiler, dest, ADD, ADD_ROWS, ADD_PAYLOAD, shift, 'add_bytes')
    if not os.path.samestat(before, dest.stat()) or dest.read_bytes() != blob:
        raise AssertionError('implicit shift replaced the checked output')
    print('PASS: explicit Sys ADD, identical ELF, QEMU cold and maximal safe doubling, implicit shift rejected')


if __name__ == '__main__':
    seed = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'bootstrap/native.elf'
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as scratch:
        check(Path(scratch).resolve(), seed)
