#!/usr/bin/env python3
"""Transport a pinned text fixture or serialized input to bootstrap/replay.form."""
import argparse
from hashlib import sha256
import importlib
import os
from pathlib import Path
import struct
import sys
import tempfile

from native_artifact import publish_bytes

native = importlib.import_module('native-build')
BOOT = Path(__file__).resolve().parents[1]/'bootstrap'
MAX_IMAGE = 4096 * 32
MAX_INPUT = 16384  # bytes for text, words for serialized input


def replay(image, source, compiler, root, *, text):
    if not 0 < len(image) <= MAX_IMAGE or len(image) % 32:
        raise ValueError('invalid replay instruction span')
    unit = 1 if text else 8
    if not 0 < len(source) <= MAX_INPUT * unit or len(source) % unit:
        raise ValueError('invalid replay input span')
    if text:
        pins = (BOOT/'replay.sha256').read_text().splitlines()
        if sha256(source).hexdigest() not in {line.split()[0] for line in pins if line.strip()}:
            raise ValueError('unrecognized bootstrap fixture')
    count = len(source) // unit
    header = struct.pack('<3Q', 1 if text else 2, len(image) // 32, count)
    payload = header + image + (native.widen(source) if text else source)
    executable = native.kernel('replay', compiler, root)
    index, code, result = native.stage(executable, payload, native.FORM, 4 * count)
    if code:
        if code == 2 and index < len(image) // 32:
            opcode, = struct.unpack_from('<Q', image, 32 * index)
            raise ValueError(f'unsupported opcode {opcode} at {index}')
        reason = {1: 'invalid replay frame', 3: 'invalid instruction operands',
                  4: 'invalid pc', 5: 'invalid memory access', 6: 'RV64 addition overflow',
                  7: 'Form execution exhausted fuel', 8: 'invalid output cursor'}
        raise ValueError(f"{reason.get(code, 'invalid replay status')} at {index}")
    # Even a valid empty output requires explicit completion, not zeroed RAM.
    if not 0 < index < 5_000_000 or len(result) % 32:
        raise ValueError('invalid replay completion')
    return result, index


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument('--replay', dest='text', action='store_true')
    mode.add_argument('--serialized', dest='text', action='store_false')
    cli.add_argument('image', type=Path)
    cli.add_argument('input', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('compiler', type=Path, nargs='?', default=BOOT/'native.elf')
    args = cli.parse_args()
    with args.image.open('rb') as stream:
        image = stream.read(MAX_IMAGE + 1)
    with args.input.open('rb') as stream:
        source = stream.read(MAX_INPUT * (1 if args.text else 8) + 1)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'), prefix='replay.') as work:
        result, steps = replay(image, source, args.compiler, Path(work).resolve(), text=args.text)
    publish_bytes(result, args.output)
    print(f'Form replay: {len(result)} bytes, {steps} steps')


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, RuntimeError, struct.error) as error:
        sys.exit(str(error))
