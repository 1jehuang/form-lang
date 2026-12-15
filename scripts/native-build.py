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
MAX_TEXT = form_source.MAX_TEXT


def address(word):
    return 0x82000000 + word * 8


def widen(text):
    framed = bytearray(8 * (len(text) + 1))
    framed[:-8:8] = text
    return framed


def compile_bytes(data, compiler, kind, *, need_image=False):
    if not 0 < len(data) <= MAX_TEXT or 0 in data:
        raise ValueError('invalid compiler text span')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'), prefix='form.') as work:
        tmp = Path(work).resolve()
        snapshot = tmp/'text'
        framed = widen(data)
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


def stage(executable, payload, output, limit):
    """Run a frontend. Only a checked, complete output span crosses stages."""
    with tempfile.TemporaryDirectory(dir=executable.parent, prefix='stage.') as work:
        tmp = Path(work)
        snapshot = tmp/'source'
        data = bytes(24) + payload
        base = address(TXT-3)
        snapshot.write_bytes(data)
        loaders = ['-device', f'loader,file={snapshot},addr={base},force-raw=on']
        with halted(executable, tmp, loaders, expected_input=(base, data)) as dump:
            index, code, words = struct.unpack('<3Q', dump(base, 24, 'status'))
            if words > limit:
                raise ValueError(f'invalid {executable.stem} output length')
            result = dump(address(output), words*8, 'frame') if words else b''
    return index, code, result


def assemble(text, assembler):
    if not 0 < len(text) <= MAX_TEXT or 0 in text:
        raise ValueError('invalid named source span')
    _, _, words = stage(assembler, widen(text), SERIAL, MAX_TEXT)
    if not words:
        raise ValueError('native assembler rejected named program')
    return bytes(w for w, in struct.iter_unpack('<Q', words))


def lower(text, compiler, root):
    if text.startswith(b'registers'):
        return assemble(text, kernel('registers-seed', compiler, root))
    return text


def kernel(rule, compiler, root):
    executable = root/f'{rule}.elf'
    if not executable.exists():
        text, declarations = form_source.parse((ROOT/f'bootstrap/{rule}.form').read_bytes())
        if declarations:
            raise ValueError('unexpected checker declarations')
        data, _ = compile_bytes(lower(text, compiler, root), compiler, 'elf')
        executable.write_bytes(data)
    return executable


def parse_terms(text, compiler, root, names):
    if not 0 < len(text) <= MAX_TEXT or 0 in text:
        raise ValueError('invalid proof source length')
    parser = kernel('parse', compiler, root)
    index, code, frame = stage(parser, widen(text), SERIAL, 2*MAX_TEXT+1)
    if not frame:
        reason = {2: 'unknown term name', 3: 'duplicate declaration', 4: 'term too deep'}
        where = names[index-1] if 1 <= index <= len(names) else 'module'
        raise ValueError(f"{reason.get(code, 'invalid term syntax')} in {where}")
    if len(frame) < 24 or len(frame) % 16 != 8 or struct.unpack_from('<Q', frame)[0] != len(frame)//16:
        raise ValueError('invalid native term action count')
    return frame


def parse_affine(text, image, compiler, root):
    if len(image) % 8 or len(image) > 32*MAX_TEXT or not 0 < len(text) <= MAX_TEXT or 0 in text:
        raise ValueError('invalid affine input span')
    words = len(image)//8
    data = struct.pack('<Q', words) + image + widen(text)
    parser = kernel('affine_source', compiler, root)
    _, code, frame = stage(parser, data, FORM, 3 + words + 2*len(text))
    if code or not frame:
        reasons = {2: 'expected register 0..26', 3: 'expected input register or unsigned 64-bit constant',
                   4: 'affine requires only RV64 register loads (L) and additions (P)',
                   5: 'missing or incomplete Form instructions'}
        raise ValueError(reasons.get(code, 'invalid affine syntax'))
    instructions, terms, _ = struct.unpack_from('<3Q', frame)
    if (4*instructions != words or not terms or len(frame) != 8*(3 + words + 2*terms)
            or frame[24:24+len(image)] != image):
        raise ValueError('invalid native affine frame')
    return frame


def parse_logic(text, compiler, root):
    if not 0 < len(text) <= 2*MAX_TEXT or 0 in text:
        raise ValueError('invalid logic source length')
    parser = kernel('logic_source', compiler, root)
    # Header, tactics, interned triples and specialization tables.
    _, code, frame = stage(parser, widen(text), SERIAL, 2 + 3*8192 + 4*250000)
    if code or not frame:
        reasons = {2: 'expected closing parenthesis', 3: 'index must be fresh',
                   4: 'expected generalize NAME or at N EARLIER_INDEX',
                   5: 'expected a single index binder', 6: 'expected bound predicate index',
                   7: 'expected ledger name', 8: 'induct on the first ledger only, without repetitions',
                   9: 'induction variable absent from ledger predicates'}
        raise ValueError(reasons.get(code, 'invalid or excessive logic formula or tactics'))
    steps, goal = struct.unpack_from('<2Q', frame)
    if not 1 <= steps <= 8192 or not TXT+2+3*steps <= goal <= TXT+len(frame)//8-3:
        raise ValueError('invalid native logic frame')
    return frame


def verify(image, claims, compiler):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'), prefix='proof.') as work:
        root = Path(work).resolve()
        for i, (rule, names, frame) in enumerate(form_source.frames(claims)):
            if rule == 'term':
                frame = parse_terms(frame, compiler, root, names)
            elif rule == 'affine':
                frame = parse_affine(frame, image, compiler, root)
            elif rule == 'logic':
                frame = parse_logic(frame, compiler, root)
            else:
                raise ValueError('unknown proof rule')
            checker = kernel(rule, compiler, root)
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
        data, claims = form_source.parse(form_source.resolve(source, data), proof_only_allowed=check)
    if check and not claims:
        raise ValueError('no theorems to check')
    result, image = b'', b''
    if data:
        if source.suffix == '.form' and data.startswith(b'registers'):
            with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
                data = lower(data, compiler, Path(work).resolve())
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
