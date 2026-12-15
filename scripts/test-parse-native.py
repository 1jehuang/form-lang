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


def reflection(root):
    # The explicit expression and the real macro must deliver *identical*
    # action streams, including underneath binders with the same names.
    source = b'def f : Type := fun (row : Type) (z : Type) => row @image (@image z)'
    explicit = (b'(fun (W : Type2) (I : Type3) (even : W -> W) (odd : W -> W) (z : W) '
                b'(row : W -> W -> W -> W -> I -> I) (nil : I) => '
                b'row z (even (odd z)) z z (row (odd z) (odd z) z (even (odd z)) nil))')
    oracle = Module()
    oracle.add(source.replace(b'@image', explicit))
    image = struct.pack('<8Q', 0, 2, 0, 0, 1, 1, 0, 2)
    assert native.parse_terms(source, COMPILER, root, [], image) == oracle.frame()

    # Inspect full-width words without expanding them into unary Count.
    # Decode the emitted variables from outermost (low bit) to innermost.
    words = [0, 1, 1 << 63, 2**64-1, 0xdeadbeef, 0x1234567887654321, 3, 0]
    image = struct.pack('<8Q', *words)
    source = b'def a : Type := @image'
    for large in (False, True):
        # At the maximum hosted text length the NUL itself lies at SERIAL.
        text = source.ljust(native.MAX_CLOSURE if large else native.MAX_TEXT)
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
    for size in (0, 1, 3, 5, 524289, 2**64-1):
        payload = native.widen(source) + struct.pack('<Q', size) + image
        _, code, result = native.stage(guest, payload, native.SERIAL, 2*native.MAX_TEXT+1)
        assert code == 1 and not result, size

    # Cost: 3 for the first declaration, 45 fixed for the second, then
    # ten actions per row and two per significant bit of the final word.
    text = b'def P : Type := Prop\n' + source
    for large, budget in ((False, native.MAX_TEXT), (True, native.MAX_CLOSURE)):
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
                 b'def x : Type := (fun (a : Type) => a) a', b'def x : Type := Prop @',
                 b'def x : Type := ' + b'Prop -> '*129 + b'Prop',
                 b'def x : Type := ' + b'Prop '*129 + b'Prop',
                 b'def x : Type := ' + b'(' * 129 + b'Prop' + b')' * 129):
        try:
            parse(line)
        except ValueError as error:
            assert 'in module' in str(error), error
        else:
            raise AssertionError(f'unexpectedly parsed {line[:70]!r}')
    print('PASS: native parser matches reference bytes and rejects malformed terms')
    reflection(root)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        test(Path(tmp).resolve())
