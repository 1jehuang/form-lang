"""Compare the native parser's exact action bytes with a test-only oracle."""
import importlib
import os
from pathlib import Path
import struct
import tempfile

import form_source
from form_terms import Module


ROOT = Path(__file__).resolve().parents[1]
native = importlib.import_module('native-build')
COMPILER = ROOT/'bootstrap/native.elf'
SMALL_IMAGE = struct.pack('<8Q', 0, 2, 0, 0, 1, 1, 0, 2)
IMAGE_TERM = (b'(fun (W : Type2) (I : Type3) (even : W -> W) (odd : W -> W) (z : W) '
              b'(row : W -> W -> W -> W -> I -> I) (nil : I) => '
              b'row z (even (odd z)) z z (row (odd z) (odd z) z (even (odd z)) nil))')


def reflection(root):
    # The explicit expression and the real macro must deliver *identical*
    # action streams, including underneath binders with the same names.
    source = b'def f : Type := fun (row : Type) (z : Type) => row @image (@image z)'
    oracle = Module()
    oracle.add(source.replace(b'@image', IMAGE_TERM))
    assert native.parse_terms(source, COMPILER, root, [], SMALL_IMAGE) == oracle.frame()

    # Inspect full-width words without expanding them into unary Count.
    # Decode the emitted variables from outermost (low bit) to innermost.
    words = [0, 1, 1 << 63, 2**64-1, 0xdeadbeef, 0x1234567887654321, 3, 0]
    image = struct.pack('<8Q', *words)
    source = b'def a : Type := @image'
    # The NUL can coincide with SERIAL or be overwritten further inside
    # the action buffer. Exercise both boundaries, including the quote.
    for large, limit in ((False, native.MAX_TEXT), (True, native.SERIAL-native.TXT),
                         (True, native.MAX_CLOSURE)):
        text = source.ljust(limit)
        frame = native.parse_terms(text, COMPILER, root, [], image, large=large)
        actions = iter(struct.iter_unpack('<QQ', frame[8:]))
        for _ in range(36):  # target and the seven checked binder types
            next(actions)
        for i, word in enumerate(words):
            if i % 4 == 0:
                assert next(actions) == (1, 2)  # row
            for bit in range(word.bit_length()):
                assert next(actions) == (1, 5 - ((word >> bit) & 1))
            assert next(actions) == (1, 3)  # zero
            for _ in range(word.bit_length() + 1):
                assert next(actions) == (6, 0)
        assert list(actions) == [(1, 1)] + [(6, 0)]*2 + [(5, 0)]*7 + [(7, 0)]

    # Raw parser controls bypass the adapter's image-size validation.
    guest = native.kernel('parse', COMPILER, root)
    over = native.widen(source.ljust(native.MAX_CLOSURE + 1)) + struct.pack('<Q', len(words)) + image
    _, code, result = native.stage(guest, over, native.SERIAL, 2*native.MAX_ACTIONS+1, large=True)
    assert code == 1 and not result
    for size in (0, 1, 3, 5, 524289, 2**64-1):
        payload = native.widen(source) + struct.pack('<Q', size) + image
        _, code, result = native.stage(guest, payload, native.SERIAL, 2*native.MAX_TEXT+1)
        assert code == 1 and not result, size

    # Cost: 3 for the first declaration, 45 fixed for the second, then
    # ten actions per row and two per significant bit of the final word.
    text = b'def P : Type := Prop\n' + source
    for large, budget in ((False, native.MAX_TEXT), (True, native.MAX_ACTIONS)):
        rows, extra = divmod(budget-48, 10)
        for cost in (extra, extra+2):
            image = bytes(32*rows-8) + struct.pack('<Q', 2**(cost//2)-1)
            payload = native.widen(text) + struct.pack('<Q', 4*rows) + image
            count, code, frame = native.stage(guest, payload, native.SERIAL, 2*budget+1, large=large)
            if cost == extra:
                assert (count, code, len(frame)) == (2, 0, 8+16*budget)
                assert struct.unpack_from('<Q', frame)[0] == budget
            else:
                assert code == 1 and not frame
    print('PASS: exact closed image fold, 64-bit fields, snapshot overlap and both action limits')


def byte_fold(data):
    # Construct ordinary Form syntax, not parser actions. Double and add
    # from the most significant bit, leaving a zero byte exactly z.
    tail = b'nil'
    for byte in reversed(data):
        value = b'z'
        for bit in f'{byte:b}'.lstrip('0'):
            op = b'even' if bit == '0' else b'odd'
            value = b'(' + op + b' ' + value + b')'
        tail = b'(row ' + value + b' ' + tail + b')'
    return (b'(fun (B : Type2) (L : Type3) (even : B -> B) (odd : B -> B) (z : B) '
            b'(row : B -> L -> L) (nil : L) => ' + tail + b')')


def byte_reflection(root):
    program = b'A\x01\x7f\x80\xff\n'
    # Little-endian 0x80ff0001, an all-zero cell, then ECALL through EOF.
    payload = bytes.fromhex('0100ff80 00000000 73000000')
    lines = [b'def f : Type := fun (B : Type) (row : B) (z : B) => row @source '
             b'(fun (row : B) (nil : B) => @payload (@source row) (@image nil)) z @payload',
             b'def g : @payload -> Type := f @source']
    oracle = Module()
    for line in lines:
        oracle.add(line.replace(b'@image', IMAGE_TERM).replace(b'@source', byte_fold(program))
                   .replace(b'@payload', byte_fold(payload)))
    for large, budget in ((False, native.MAX_TEXT), (True, native.MAX_ACTIONS)):
        # End the last atom at the text limit. In hosted mode the action
        # stream can overlap input, so the snapshots must already be complete.
        text = b'\n'.join(lines).rjust(native.MAX_CLOSURE if large else budget)
        frame = native.parse_terms(text, COMPILER, root, ['f', 'g'], SMALL_IMAGE,
                                   large=large, program=program, payload=payload)
        assert frame == oracle.frame(), large
    print('PASS: exact closed source and little-endian payload folds, shadowing and snapshot overlap')


def byte_guest(root):
    # Supply raw guest cells so neither host-side validation nor a matching
    # endian mistake in the adapter can make a broken parser pass.
    guest = native.kernel('parse', COMPILER, root)
    decl = b'def f : Type := '

    def cells(*values):
        return struct.pack(f'<{len(values)}Q', *values)

    def run(text, spans, large=False):
        budget = native.MAX_ACTIONS if large else native.MAX_TEXT
        return native.stage(guest, native.widen(text) + spans, native.SERIAL, 2*budget+1, large=large)

    def reject(atom, spans):
        assert run(decl + atom, spans) == (1, 1, b''), (atom, spans)

    image = cells(4, 0, 2, 0, 0)
    source = image + cells(1, 255)
    payload = source + cells(3, 0xffffffff, 0x80000100, 0x73)
    octets = bytes.fromhex('ffffffff 00010080 73000000')
    for atom, spans, data in ((b'@source', source, b'\xff'),
                              (b'@payload', payload, octets)):
        oracle = Module()
        oracle.add(decl + byte_fold(data))
        assert run(decl + atom, spans) == (1, 0, oracle.frame()), atom
        for bad in (atom[:-1], atom[:-1]+b'X', atom+b'X', atom+b'0', atom+b'_',
                    b'Prop'+atom, atom+b'(Prop)', atom+atom):
            reject(bad, payload)
        # Both quotes require an ISA image and a counted, non-NUL source.
        reject(atom, b'')
        reject(atom, cells(3, 0, 2, 0, 1, 65, 1, 0x73))
        reject(atom, image)
        for size in (0, 2**64-1):
            reject(atom, image + cells(size, 65, 1, 0x73))
        for byte in (0, 256, 2**64-1):
            reject(atom, image + cells(2, 65, byte, 1, 0x73))
    reject(b'@payload', source)
    for size in (0, 2**64-1):
        reject(b'@payload', source + cells(size, 0x73))
    for word in (2**32, 2**64-1):
        reject(b'@payload', source + cells(2, 0x73, word))

    # A maximum payload would itself exceed the action budget. An unknown
    # target distinguishes successful snapshotting (2) from a bad span (1)
    # before expansion. Supply every cell, including the first excess one.
    for n, m, code in ((native.MAX_TEXT, native.MAX_PAYLOAD//4, 2),
                       (native.MAX_TEXT+1, 1, 1), (1, native.MAX_PAYLOAD//4+1, 1)):
        spans = image + cells(n) + cells(65)*n + cells(m) + bytes(8*m)
        assert run(b'def f : Missing := @payload', spans) == (1, code, b''), (n, m)
    print('PASS: standalone byte folds, quote syntax, missing lengths and out-of-range guest cells')

    # A declaration costs 36 fixed actions, 16 per space and 28 for
    # [1, 1, 1, 7]. Changing 7 to 3 saves two, adding a declaration costs
    # three (one over at commit). 255 overflows inside the final byte.
    for large, budget in ((False, native.MAX_TEXT), (True, native.MAX_ACTIONS)):
        spaces = (budget-64)//16
        for prefix, last in ((b'', 7), (b'def P : Type := Prop\n', 3), (b'', 255)):
            program = cells(spaces+4) + cells(32)*spaces + cells(1, 1, 1, last)
            words = cells(spaces//4+1) + cells(0x20202020)*(spaces//4) + cells(last << 24 | 0x010101)
            for atom, spans in ((b'@source', image + program), (b'@payload', source + words)):
                index, code, frame = run(prefix + decl + atom, spans, large)
                if last == 7:
                    assert (index, code, len(frame)) == (1, 0, 8+16*budget)
                    assert frame[:8] == cells(budget)
                else:
                    assert (index, code, frame) == (2 if prefix else 1, 1, b''), (atom, budget, last)
    print('PASS: exact byte quote action limits, one-action and in-fold overflow in both modes')


def depth_limits(root):
    # The recursive Python oracle and the pinned core stop at 128. For
    # the live parser's deeper inputs, construct the action bytes directly.
    # These are parser-only controls, not claims that Prop Prop typechecks.
    pair = struct.Struct('<QQ').pack
    prop, bind = pair(0, 0), pair(3, 0)
    (root/'core').mkdir()
    for rule, limit in (('core/parse', 128), ('parse', 4096)):
        guest = native.kernel(rule, COMPILER, root)
        for n in sorted({128, 129, limit, limit+1}):
            for body, actions in (
                (b'Prop -> '*n + b'Prop', (prop + bind)*n + prop + pair(4, 0)*n),
                (b'Prop '*n + b'Prop', prop + (prop + pair(6, 0))*n),
                (b'('*n + b'Prop' + b')'*n, prop),
                (b'fun ' + b'(x : Prop) '*n + b'=> x', (prop + bind)*n + pair(1, 1) + pair(5, 0)*n),
            ):
                request = native.widen(b'def x : Type := ' + body) + bytes(24)
                result = native.stage(guest, request, native.SERIAL, 2*native.MAX_TEXT+1)
                if n > limit:
                    assert result == (1, 4, b''), (rule, n, body[:20])
                else:
                    code = pair(0, 1) + actions + pair(7, 0)
                    frame = struct.pack('<Q', len(code)//16) + code
                    assert result == (1, 0, frame), (rule, n, body[:20])
    print('PASS: exact core (128) and live (4096) depth limits and rejection without a partial frame')


def counts(root):
    # Audit the actual serialized actions, including the shifted variables
    # under g and y. At the upper bound the direct surface term is too deep.
    pair = struct.Struct('<QQ').pack
    var = lambda i: pair(1, i)
    enter, arrow, close, apply = (pair(i, 0) for i in (3, 4, 5, 6))
    prefix = pair(0, 1) + pair(0, 2) + enter + var(1) + enter + var(2) + arrow + enter + var(2) + enter
    for value in (0, 1, 63, *range(64, 81), 4396, 8192, 65535):
        if value < 64:
            body = var(2)*value + var(1) + apply*value
        else:
            q, r = divmod(value, 16)
            body = (var(3) + enter + var(4) + arrow + enter + var(1)*q + var(3)*r + var(2) +
                    apply*(q+r) + close + var(3) + enter + var(3)*16 + var(1) + apply*16 + close + apply)
        code = prefix + body + close*3 + pair(7, 0)
        source = f'def x : Type := {value}'.encode()
        frame = native.parse_terms(source, COMPILER, root, [])
        assert frame == struct.pack('<Q', len(code)//16) + code, value
    print('PASS: compact Count frame, both thresholds, all residues and maximum literal')


def test(root):
    def parse(source):
        return native.parse_terms(source, COMPILER, root, [])

    core = ROOT/'FormLang/Core.form'
    for lines in (
        list(form_source.declarations(form_source.resolve(core, core.read_bytes()))),
        [b'def Foo : Type := Prop', b'def bar : Foo := (fun (Foo : Foo) (b : Foo) => b) Foo'],
        [b'def level%d : Type30 := Type%d' % (i, i) for i in range(1, 31)],
        [b'def f : Type := ' + b'(' * 128 + b'Prop' + b')' * 128],
        [b'def f : Type := ' + b'fun (x : Type) ' + b'(x : x) '*127 + b'=> x'],
        [b'def f : Type := ' + b'Prop -> '*128 + b'Prop'],
        [b'def f : Type := ' + b'Prop '*128 + b'Prop'],
    ):
        oracle = Module()
        for line in lines:
            oracle.add(line)
        assert parse(b'\n'.join(lines)) == oracle.frame(), lines[0]

    for line in (b'def X : Type := X', b'theorem x : Prop by term later',
                 b'def Prop : Type := Prop', b'def x : Type01 := Prop',
                 b'def x : Type31 := Prop', b'def x : Type := Prop(Prop)',
                 b'def x : Type := fun (a : Type), a', b'def x : Type := Prop\ndef x : Type := Prop',
                 b'def x : Type := (fun (a : Type) => a) a', b'def x : Type := Prop @'):
        try:
            parse(line)
        except ValueError as error:
            assert 'in module' in str(error), error
        else:
            raise AssertionError(f'unexpectedly parsed {line[:70]!r}')
    print('PASS: native parser matches reference bytes and rejects malformed terms')
    depth_limits(root)
    counts(root)
    reflection(root)
    byte_reflection(root)
    byte_guest(root)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        test(Path(tmp).resolve())
