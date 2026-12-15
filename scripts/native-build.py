#!/usr/bin/env python3
"""Build Sys or .form with the native compiler and check declared Form theorems."""
import argparse
import os
from pathlib import Path
import struct
import sys
import tempfile

import form_source
from native_artifact import publish_bytes
from rv64_guest import halted

ROOT = Path(__file__).resolve().parents[1]
TXT, SERIAL, FORM, ELF = 0x80000, 0x100000, 0x200000, 0x500000
MAX_TEXT = 131072


def address(word):
    return 0x82000000 + word * 8


def compile_bytes(data, compiler, kind, *, need_image=False):
    if not 0 < len(data) <= MAX_TEXT or 0 in data:
        raise ValueError('invalid compiler text span')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'), prefix='form.') as work:
        tmp = Path(work).resolve()
        snapshot = tmp/'text'
        framed = bytearray(8 * (len(data) + 1))
        framed[:-8:8] = data
        snapshot.write_bytes(framed)
        loaders = ['-device', f'loader,file={snapshot},addr={address(TXT)},force-raw=on']
        with halted(compiler, tmp, loaders, expected_input=(address(TXT), framed)) as dump:
            def cursor(base):
                return struct.unpack('<Q', dump(address(base-1), 8, str(base)))[0]
            words = cursor(FORM) - FORM
            if not 0 <= words <= 4*len(data) or words % 4:
                raise ValueError('invalid compiler output cursor')
            image = b''
            if words and (need_image or kind == 'form'):
                image = dump(address(FORM), words*8, 'image')
            if kind == 'elf':
                base = ELF
                count = cursor(ELF) - ELF
                if not 0x1400 < count <= 0x1400 + 0xec000//4:
                    raise ValueError('native compiler rejected program')
            elif kind == 'serialized':
                base = SERIAL
                count = cursor(SERIAL) - SERIAL
                if not 0 < count <= 5*len(data):
                    raise ValueError('invalid serialization cursor')
            else:
                return image, image
            result = dump(address(base), count*8, 'output') if count else b''
        if kind == 'elf':
            # Pure narrowing of guest-generated cells, including the entire ELF shell.
            result = b''.join(struct.pack('<I', w) for w, in struct.iter_unpack('<Q', result))
        return result, image


def verify(image, claims, compiler):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'), prefix='proof.') as work:
        root = Path(work).resolve()
        for i, (rule, names, frame) in enumerate(form_source.frames(image, claims)):
            checker = root/f'{rule}.elf'
            if not checker.exists():
                kernel, declarations = form_source.parse((ROOT/f'bootstrap/{rule}.form').read_bytes())
                if declarations:
                    raise ValueError('unexpected checker declarations')
                executable, _ = compile_bytes(kernel, compiler, 'elf')
                checker.write_bytes(executable)
            tmp = root/str(i)
            tmp.mkdir()
            # Include a zero verdict in the read-back so a missing store fails closed.
            base = address(TXT-1)
            data = bytes(8) + frame
            snapshot = tmp/'claim'
            snapshot.write_bytes(data)
            loaders = ['-device', f'loader,file={snapshot},addr={base},force-raw=on']
            with halted(checker, tmp, loaders, expected_input=(base, data)) as dump:
                if dump(base, 8, 'verdict') != struct.pack('<Q', 1):
                    if rule == 'term':
                        index, = struct.unpack('<Q', dump(base-8, 8, 'failed-index'))
                        if 1 <= index <= len(names):
                            raise ValueError(f'declaration {names[index-1]} failed type checking')
                        raise ValueError('invalid dependent proof module')
                    raise ValueError(f'theorem {names[0]} failed')
            for name in names:
                print(f'checked {name} by {rule}')


def build(source, output, compiler, kind, reference=None, check=False):
    if check and (output or reference or source.suffix != '.form' or kind != 'elf'):
        raise ValueError('--check expects a .form source without output, reference or kind')
    if not check and output is None:
        raise ValueError('missing output path')
    with source.open('rb') as stream:
        data = stream.read(MAX_TEXT + 1)
    if not 0 < len(data) <= MAX_TEXT or 0 in data:
        raise ValueError('invalid compiler text span')
    claims = {}
    if source.suffix == '.form':
        data, claims = form_source.parse(data, proof_only_allowed=check)
    if check and not claims:
        raise ValueError('no theorems to check')
    result, image = b'', b''
    if data:
        result, image = compile_bytes(data, compiler, kind, need_image=bool(claims))
    if claims:
        verify(image, claims, compiler)
    if check:
        return
    publish_bytes(result, output, reference.read_bytes() if reference is not None else None)
    print(f'{source} -> {output} ({len(result)} {kind} bytes)')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('source', type=Path)
    cli.add_argument('output', type=Path, nargs='?')
    cli.add_argument('--check', action='store_true', help='check .form theorems without publishing code')
    cli.add_argument('compiler', type=Path, nargs='?', default=ROOT/'bootstrap/native.elf')
    cli.add_argument('--reference', type=Path, help='require byte equality before publication')
    cli.add_argument('--kind', choices=('form', 'serialized', 'elf'), default='elf')
    try:
        build(**vars(cli.parse_args()))
    except (ValueError, RuntimeError, OSError, struct.error) as error:
        sys.exit(str(error))
