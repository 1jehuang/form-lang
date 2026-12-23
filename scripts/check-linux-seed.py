#!/usr/bin/env python3
"""Reference-only cross-build. Do not run the Linux seed, even to parse inputs."""
from hashlib import sha256
import importlib
import os
from pathlib import Path
import struct
import sys
import tempfile

native = importlib.import_module('native-build')
ROOT = Path(__file__).resolve().parents[1]
BOOT = ROOT / 'bootstrap'


def cross_build(compiler, work):
    # The transport only frames named inputs and transports cells. The RV64
    # Form module reader, assembler, compiler and Linux backend supply the code.
    resources = (BOOT / 'host.txt').read_bytes()
    modules = {}
    for line in resources.splitlines():
        number, value = line.split(b' ', 1)
        slot = int(number) - 400
        if 7 <= slot <= 63:
            if slot in modules:
                raise ValueError(f'duplicate host module {slot}')
            modules[slot] = ROOT / value.decode('ascii')
    frame = bytearray()
    for slot, source in sorted(modules.items()):
        text, jobs = native.module(source, source.read_bytes(), compiler, work)
        if jobs:
            raise ValueError(f'unexpected proof jobs in {source}')
        image, _ = native.compile_bytes(text, compiler, 'form')
        frame += struct.pack('<QQ', slot, len(image) // 8) + image
    frame += struct.pack('<QQ', 0, len(resources)) + native.widen(resources)[:-8]
    # Aggregate host tape, not an individual module's 524288-word quota.
    if len(frame) > 589824 * 8:
        raise ValueError('excess Linux backend input')
    backend = native.kernel('linux', compiler, work)
    _, code, blob = native.stage(backend, frame, native.FORM, 800000)
    if code or not blob:
        raise ValueError('Linux backend rejected toolchain')
    return blob


def main(compiler):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        image = cross_build(compiler, Path(tmp).resolve())
    digest = sha256(image).hexdigest()
    if image != (ROOT / 'form').read_bytes():
        sys.exit('Linux seed differs from the RV64 cross-build')
    if (BOOT / 'form.sha256').read_bytes() != f'{digest}  form\n'.encode():
        sys.exit('Linux seed digest mismatch')
    print(f'PASS: RV64 cross-built Linux seed ({len(image)} bytes), SHA256 {digest}')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else BOOT / 'native.elf')
