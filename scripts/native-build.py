#!/usr/bin/env python3
"""Compatibility launcher. Only explicit RV64 seeds use the QEMU reference adapter."""
import argparse
import os
from pathlib import Path
import stat
import struct
import sys
import tempfile
from typing import NamedTuple

from native_artifact import publish_bytes
from rv64_guest import halted

ROOT = Path(__file__).resolve().parents[1]
TXT, SERIAL, FORM, ELF = 0x80000, 0x100000, 0x200000, 0x500000
MAX_TEXT = 131072
MAX_CLOSURE = 1048576
MAX_SNAPSHOT = 2097152
MAX_ACTIONS = 524288
PAYLOAD_START, MAX_PAYLOAD = 0x5000, 0xec000


def address(word):
    return 0x82000000 + word * 8


def widen(text):
    framed = bytearray(8 * (len(text) + 1))
    framed[:-8:8] = text
    return framed


def narrow(frame):
    # Reject non-byte cells rather than masking their high bits.
    return bytes(w for w, in struct.iter_unpack('<Q', frame))


def compile_bytes(data, compiler, kind, *, need_image=False):
    return compile_snapshot(data, compiler, kind, need_image=need_image)[:2]


def compile_snapshot(data, compiler, kind, *, need_image=False, relocations=None):
    """Return the chosen artifact, ISA and little-endian payload from one halt."""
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
            if relocations is not None:
                if not 0 < words <= 65536:
                    raise ValueError('invalid SIMD image length')
                relocations.extend(dump(address(0x400000), (words//4 + 1)*8, 'relocations'))
            elf = b''
            if kind == 'elf' or need_image:
                count = cursor(ELF) - ELF
                if PAYLOAD_START < count*4 <= PAYLOAD_START + MAX_PAYLOAD:
                    cells = dump(address(ELF), count*8, 'elf')
                    # Like the Linux host, reject non-u32 cells, never truncate.
                    try:
                        elf = b''.join(struct.pack('<I', w) for w, in struct.iter_unpack('<Q', cells))
                    except struct.error:
                        pass  # No usable lowering. A payload quote will fail.
                if kind == 'elf' and not elf:
                    raise ValueError('native compiler rejected program')
            result = elf if kind == 'elf' else image
            if kind == 'serialized':
                count = cursor(SERIAL) - SERIAL
                if not 0 < count <= 5*len(data):
                    raise ValueError('invalid serialization cursor')
                result = dump(address(SERIAL), count*8, 'output')
        return result, image, elf[PAYLOAD_START:]


def stage(executable, payload, output, limit, *, large=False, start=TXT, image_claim=None):
    """Run a native stage. Clear and read back all status words before boot."""
    with tempfile.TemporaryDirectory(dir=executable.parent, prefix='stage.') as work:
        tmp = Path(work)
        base = address(TXT-3)
        header = struct.pack('<Q', MAX_ACTIONS if large else MAX_TEXT) + bytes(24)
        # Large snapshots for imports and module must not overlap the
        # output or scratch arenas. Keep the status words at TXT-3..TXT-1.
        if image_claim is not None:
            header = bytes(8) + header
        spans = [(address(TXT) - len(header), header), (address(start), payload)]
        if start == TXT:
            spans = [(address(TXT) - len(header), header + payload)]
        loaders = []
        for i, (addr, data) in enumerate(spans):
            snapshot = tmp/f'source{i}'
            snapshot.write_bytes(data)
            loaders += ['-device', f'loader,file={snapshot},addr={addr},force-raw=on']
        with halted(executable, tmp, loaders, expected_spans=spans) as dump:
            if image_claim is not None:
                image_claim.extend(dump(address(TXT-5), 8, 'image_claim'))
            index, code, words = struct.unpack('<3Q', dump(base, 24, 'status'))
            if words > limit:
                raise ValueError(f'invalid {executable.stem} output length')
            if output is None:
                return index, code, words
            result = dump(address(output), words*8, 'frame') if words else b''
    return index, code, result


class VectorProgram(NamedTuple):
    scalar: bytes
    plan: bytes


def assemble(text, assembler):
    if not 0 < len(text) <= MAX_TEXT or 0 in text:
        raise ValueError('invalid named source span')
    prefix, code, words = stage(assembler, widen(text), SERIAL, MAX_TEXT + 65536)
    if (code or prefix > 65536 or prefix % 4 or
            not 0 < len(words) - 8 * prefix <= 8 * MAX_TEXT):
        raise ValueError('native assembler rejected named program')
    scalar = narrow(words[8 * prefix:])
    return VectorProgram(scalar, words[:8 * prefix]) if prefix else scalar


def compile_simd(program, compiler, kind, root):
    """Frame only. The Form guest owns RVV encoding and both relocations."""
    table = bytearray()
    elf, image, payload = compile_snapshot(program.scalar, compiler, 'elf', need_image=True, relocations=table)
    header = struct.pack('<3Q', len(program.plan)//8, len(image)//8, len(payload)//4)
    cells = b''.join(struct.pack('<Q', w) for w, in struct.iter_unpack('<I', payload))
    lowerer = kernel('simd', compiler, root)
    size, code, frame = stage(lowerer, header + program.plan + image + cells + table,
                              9000000, 65536 + 241664, start=8500000)
    if code or not 0 < size * 8 <= len(image) or size % 4 or len(frame) != size*8 + len(cells):
        raise ValueError('invalid SIMD plan or RV64 vector lowering')
    image = frame[:8*size]
    payload = b''.join(struct.pack('<I', w) for w, in struct.iter_unpack('<Q', frame[8*size:]))
    result = elf[:PAYLOAD_START] + payload
    if kind == 'form':
        result = image
    elif kind == 'serialized':
        result = struct.pack('<2Q', 4, size//4) + image
    return result, image, payload


def kernel(rule, compiler, root):
    """Build each stage once per invocation, with no shared binary cache."""
    executable = root/f'{rule}.elf'
    if not executable.exists():
        path = ROOT/f'bootstrap/{rule}.form'
        text = path.read_bytes()
        # The seed is plain Sys. Its assembler accepts the two module passes
        # directly, including comments. No module reader bootstraps itself.
        if rule in ('imports', 'module'):
            text = assemble(text, kernel('registers-seed', compiler, root))
        elif rule != 'registers-seed':
            text, jobs = module(path, text, compiler, root)
            if jobs:
                raise ValueError('unexpected checker declarations')
        data, _ = compile_bytes(text, compiler, 'elf')
        executable.write_bytes(data)
    return executable


def sibling(path, remaining):
    # Never follow a link or block on a FIFO. Check the descriptor we read,
    # not merely the path before opening it.
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError('expected a regular sibling module')
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as stream:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError('expected a regular sibling module')
        body = stream.read(remaining + 1)
    if not 0 < len(body) <= remaining or 0 in body:
        raise ValueError('invalid import size or contents')
    return body


def resolve(source, data, compiler, root):
    """Answer the guest's file requests. Never reread an accepted snapshot."""
    reader = kernel('imports', compiler, root)
    stem = os.fsencode(source.stem)
    seen = {stem}
    snapshot = bytearray(stem + b'\0' + data + b'\0')
    remaining = MAX_CLOSURE - len(data)
    while True:
        if len(snapshot) >= MAX_SNAPSHOT:
            raise ValueError('invalid import snapshot length')
        _, code, frame = stage(reader, widen(snapshot), SERIAL, MAX_CLOSURE+2,
                               large=True, start=2700000)
        if not code and frame:
            if frame[-8:] != bytes(8):
                raise ValueError('invalid resolved module length')
            return frame
        if code != 1 or not frame:
            errors = {2: 'expected import NAME at start of module', 3: 'cyclic import',
                      4: 'import depth exceeded'}
            raise ValueError(errors.get(code, 'invalid import snapshot'))
        batch = narrow(frame)
        if not batch.endswith(b'\0'):
            raise ValueError('incomplete sibling request')
        for name in batch[:-1].split(b'\0'):
            if not name or name in seen or b'/' in name or b'.' in name or len(name) > 250:
                raise ValueError('invalid sibling request')
            seen.add(name)
            body = sibling(source.with_name(os.fsdecode(name) + '.form'), min(remaining, MAX_TEXT))
            remaining -= len(body)
            snapshot.extend(name + b'\0' + body + b'\0')


def decode_jobs(count, frame):
    """Decode the module guest's NUL-delimited output, not Form syntax."""
    fields = narrow(frame).split(b'\0')
    if len(fields) < 2 or fields[-1] or len(fields) % 2 or fields[0][:1] not in (b'\1', b'\2'):
        raise ValueError('invalid module result')
    jobs = []
    rules = {3: 'term', 4: 'logic', 5: 'affine'}
    remaining = count
    for i in range(1, len(fields)-1, 2):
        header, payload = fields[i:i+2]
        if len(header) < 2 or header[0] not in rules or not payload:
            raise ValueError('invalid module job')
        rule = rules[header[0]]
        names = header[1:].decode('ascii').split('\n')
        if not all(names) or (rule != 'term' and len(names) != 1):
            raise ValueError('invalid module job names')
        remaining -= len(names)
        jobs.append((rule, names, payload))
    if remaining:
        raise ValueError('incomplete module job list')
    return fields[0][0], fields[0][1:], jobs


def module(source, data, compiler, root):
    return module_snapshot(source, data, compiler, root)[:2]


def module_snapshot(source, data, compiler, root):
    resolved = resolve(source, data, compiler, root)
    reader = kernel('module', compiler, root)
    count, code, frame = stage(reader, resolved, SERIAL, 1100000, large=True, start=10000000)
    if code or not frame:
        errors = {1: 'expected Sys program or named registers followed by Form declarations',
                  2: 'imports must contain only explicit term declarations',
                  3: 'duplicate theorem name', 4: 'use requires an earlier logical theorem',
                  6: 'module name trie full', 7: 'proof jobs too large'}
        raise ValueError(errors.get(code, 'invalid or excessive module source or proof expansion'))
    kind, program, jobs = decode_jobs(count, frame)
    normalized = program
    if kind == 2:
        program = assemble(program, kernel('registers-seed', compiler, root))
    return program, jobs, normalized


def parse_terms(text, compiler, root, names, image=b'', *, large=False, program=b'', payload=b'',
                image_claim=None):
    budget = MAX_CLOSURE if large else MAX_TEXT
    if not 0 < len(text) <= budget or 0 in text:
        raise ValueError('invalid proof source length')
    if len(image) % 32 or len(image) > 32*MAX_TEXT:
        raise ValueError('invalid term image span')
    if len(program) > MAX_TEXT or 0 in program or len(payload) % 4 or len(payload) > MAX_PAYLOAD:
        raise ValueError('invalid term byte span')
    parser = kernel('parse', compiler, root)
    cells = b''.join(struct.pack('<Q', w) for w, in struct.iter_unpack('<I', payload))
    request = (widen(text) + struct.pack('<Q', len(image)//8) + image
               + struct.pack('<Q', len(program)) + widen(program)[:-8]
               + struct.pack('<Q', len(payload)//4) + cells)
    index, code, frame = stage(parser, request, SERIAL, 2*(MAX_ACTIONS if large else MAX_TEXT)+1,
                               large=large, image_claim=image_claim)
    if not frame:
        reason = {2: 'unknown term name', 3: 'duplicate declaration', 4: 'term too deep', 5: 'cannot infer implicit argument',
                  6: 'too many term tokens', 7: 'term name trie full'}
        where = names[index-1] if 1 <= index <= len(names) else 'module'
        raise ValueError(f"{reason.get(code, 'invalid term syntax')} in {where}")
    if code or not index or (names and index != len(names)):
        raise ValueError('invalid native term declaration count')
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


def verify(image, jobs, compiler, root, *, program=b'', payload=b''):
    linked = False
    for rule, names, text in jobs:
        if rule == 'term':
            claim = bytearray()
            frame = parse_terms(text, compiler, root, names, image, large=True, program=program,
                                payload=payload, image_claim=claim)
        elif rule == 'affine':
            frame = parse_affine(text, image, compiler, root)
        elif rule == 'logic':
            frame = parse_logic(text, compiler, root)
        else:
            raise ValueError('unknown proof rule')
        checker = kernel(rule, compiler, root)
        _, index, verdict = stage(checker, frame, None, 1, large=rule == 'term')
        if not verdict:
            if rule == 'term':
                if 1 <= index <= len(names):
                    raise ValueError(f'declaration {names[index-1]} failed type checking')
                raise ValueError('invalid dependent proof module')
            raise ValueError(f'theorem {names[0]} failed')
        if rule == 'term' and index != len(names):
            raise ValueError('invalid checked term declaration count')
        # Only a checked frame can discharge linkage. The syntax marker was
        # captured at the same parser halt, before the checker ran.
        if rule == 'term' and image and claim == struct.pack('<Q', 1):
            linked = True
        if rule == 'affine' and image and frame[16:24] == image[-24:-16]:
            linked = True
        for name in names:
            print(f'checked {name} by {rule}')
    return linked


def build(source, output, compiler, kind, reference=None, check=False, unverified=False):
    if check and (output or reference or source.suffix != '.form' or kind != 'elf'):
        raise ValueError('--check expects a .form source without output, reference or kind')
    if not check and output is None:
        raise ValueError('missing output path')
    with source.open('rb') as stream:
        data = stream.read(MAX_TEXT + 1)
    if not 0 < len(data) <= MAX_TEXT or 0 in data:
        raise ValueError('invalid compiler text span')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'), prefix='build.') as work:
        root = Path(work).resolve()
        jobs = []
        program = b''
        if source.suffix == '.form':
            data, jobs, program = module_snapshot(source, data, compiler, root)
        if check and not jobs:
            raise ValueError('no theorems to check')
        if not data and not check:
            raise ValueError('missing Form program (use --check for proof modules)')
        result, image, payload = b'', b'', b''
        if isinstance(data, VectorProgram):
            result, image, payload = compile_simd(data, compiler, kind, root)
        elif data:
            result, image, payload = compile_snapshot(data, compiler, kind, need_image=bool(jobs))
        linked = verify(image, jobs, compiler, root, program=program, payload=payload)
        if data and not linked and not unverified:
            raise ValueError('executable requires a linked proof or --unverified')
    if check:
        return
    publish_bytes(result, output, reference.read_bytes() if reference is not None else None)
    print(f'{source} -> {output} ({len(result)} {kind} bytes)')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument('--unverified', action='store_true', help='allow missing proof linkage only')
    cli.add_argument('source', type=Path)
    cli.add_argument('output', type=Path, nargs='?')
    cli.add_argument('--check', action='store_true', help='check .form theorems without publishing code')
    cli.add_argument('compiler', type=Path, nargs='?', help='explicit RV64 seed for differential checks')
    cli.add_argument('--rv64-seed', type=Path, help='explicit RV64 seed for proof-only reference checks')
    cli.add_argument('--reference', type=Path, help='require byte equality before publication')
    cli.add_argument('--kind', choices=('form', 'serialized', 'elf'), default='elf')
    try:
        args = cli.parse_args()
        explicit = vars(args).pop('rv64_seed')
        if explicit is not None:
            if args.compiler is not None:
                cli.error('specify the RV64 seed only once')
            args.compiler = explicit
        if args.compiler is None:
            os.execv(ROOT/'form', ['form', *sys.argv[1:]])
        build(**vars(args))
    except (ValueError, RuntimeError, OSError, struct.error) as error:
        sys.exit(str(error))
