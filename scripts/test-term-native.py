"""Exercise the RV64 dependent kernel, including frames no parser would emit."""
import importlib
import os
from pathlib import Path
import struct
import tempfile

from rv64_guest import halted


native = importlib.import_module('native-build')
COMPILER = native.ROOT/'bootstrap/native.elf'


def frame(*pairs):
    return struct.pack('<Q', len(pairs)) + b''.join(struct.pack('<QQ', *pair) for pair in pairs)


def check(guest, data, index, verdict, *, poison=False, large=False):
    with tempfile.TemporaryDirectory(dir=guest.parent) as work:
        tmp = Path(work)
        # Neither a missing status store nor a default-zero verdict can pass.
        base = native.address(native.TXT - 4)
        inputs = struct.pack('<QQ', 524288 if large else 131072, 0) + b'\xff'*16 + data
        (tmp/'input').write_bytes(inputs)
        loaders = ['-device', f'loader,file={tmp}/input,addr={base},force-raw=on']
        if poison:
            # Below word 262144 the guest maps RAM at DATA_PA, not BIG_PA.
            for start, address, count in ((75000, 0x80100000 + 8*75000, 25000),
                                          (16610000, native.address(16610000), 150000)):
                file = tmp/str(start)
                file.write_bytes(b'\xff' * (8*count))
                loaders += ['-device', f'loader,file={file},addr={address},force-raw=on']
        with halted(guest, tmp, loaders, expected_input=(base, inputs)) as dump:
            status = struct.unpack('<QQ', dump(base + 16, 16, 'status'))
            assert status == (index, verdict), (data[:64], status, index, verdict)
            assert dump(base + 32, len(data), 'actions') == data


def test(root):
    guest = native.kernel('term', COMPILER, root)

    def parse(text):
        return native.parse_terms(text, COMPILER, root, [])

    unit = ((0, 1), (0, 0), (7, 0))  # def T : Type := Prop
    check(guest, frame(*unit, (0, 1), (2, 1), (7, 0)), 2, 1)
    for count in (0, 131073, 2**64-1):
        check(guest, struct.pack('<Q', count), 1, 0)
    check(guest, struct.pack('<Q', 524289), 1, 0, large=True)
    for bad in (
        ((9, 0),), ((0, 32),), ((1, 0),), ((1, 1),), ((2, 0),), ((2, 2),),
        ((0, 1), (0, 0), (7, 1)), ((0, 1), (0, 0), (8, 0)),
        ((4, 0),), ((5, 0),), ((6, 0),), ((7, 0),),
        ((0, 0), (3, 0)),  # unfinished context
        ((0, 0), (3, 0), (1, 2)),  # not yet bound
        ((0, 0), (3, 0), (1, 1), (5, 0), (1, 1)),  # expired binder
        ((0, 1), (0, 0), (3, 0), (0, 0), (6, 0)),  # crosses the binder floor
    ):
        check(guest, frame(*unit, *bad), 2, 0)
    print('PASS: raw term frames, scope, theorem sort and declaration diagnostics')

    # Each 32-action definition has target Type and witness eight Prop
    # arrows ending in (fun (x : Type) => x) Prop. Fill every declaration
    # and action slot. The last input word must survive interning unchanged.
    block = (((0, 1),) + ((0, 0), (3, 0))*8 +
             ((0, 1), (3, 0), (1, 1), (5, 0), (0, 0), (6, 0)) +
             ((4, 0),)*8 + ((7, 0),))
    assert len(block)*16384 == 524288
    full = struct.pack('<Q', 524288) + frame(*block)[8:]*16384
    check(guest, full, 1, 0)  # small frames retain their original bound
    check(guest, full, 16384, 1, large=True, poison=True)
    check(guest, full[:-16] + struct.pack('<QQ', 8, 0), 16384, 0, large=True)
    overflow = struct.pack('<Q', 3*16385) + frame(*unit)[8:]*16385
    check(guest, overflow, 16385, 0)
    print('PASS: maximal hosted frame, final failure index and declaration limit')

    # Both Pis use the same newer child and tag. Swapping children must not
    # alias their normal forms or admit the witness at the wrong type.
    check(guest, parse(b'def good : Prop -> Type := fun (p : Prop) => Prop'), 1, 1)
    check(guest, parse(b'def bad : Type -> Prop := fun (p : Prop) => Prop'), 1, 0)
    # The first index 32 predates its cache slot. Find the same node again
    # after allocating many Pis, and compute its type under fresh binders.
    binders = b'(A : Type) ' + b'(b : Type) '*31
    sparse = (b'def sparse : forall ' + binders + b', A -> A := fun ' + binders +
              b'(x : A) => x')
    check(guest, parse(sparse), 1, 1, poison=True)
    check(guest, parse(sparse.replace(b'(x : A)', b'(x : b)')), 1, 0, poison=True)

    # Inserting x beneath K's y binder must lift it, not capture it. Reuse
    # exactly the same indices in a new declaration with arguments reversed.
    k = b'def K : forall (A : Type), A -> A -> A := fun (A : Type) (x : A) (y : A) => x\n'
    args = b'(A : Type) (B : A -> Type) (x : A) (y : A) (f : forall (z : A), B z)'
    first = b'def first : forall ' + args + b', B (K A x y) := fun ' + args + b' => f x\n'
    second = b'def second : forall ' + args + b', B (K A y x) := fun ' + args + b' => f '
    check(guest, parse(k + first + second + b'y'), 3, 1)
    check(guest, parse(k + first + second + b'x'), 3, 0)
    print('PASS: exact bucket keys, sparse indices and capture-avoiding substitutions')

    # Replay the real stream twice. Absolute references in the second copy
    # still name the first copy's checked declarations. This crosses the
    # side-table cutoff and exercises both split and fallback buckets.
    path = native.ROOT/'FormLang/Refine.form'
    _, jobs = native.module(path, path.read_bytes(), COMPILER, root)
    (rule, names, text), = jobs
    assert rule == 'term'
    actions = native.parse_terms(text, COMPILER, root, names)
    count, = struct.unpack_from('<Q', actions)
    twice = struct.pack('<Q', 2*count) + actions[8:]*2
    check(guest, twice, 2*len(names), 1, poison=True)
    print('PASS: doubled Refine closure with prefilled lookup tables')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        test(Path(work).resolve())
