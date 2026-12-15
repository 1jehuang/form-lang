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
        spans = [(base, inputs)]
        if poison:
            # Unlike all-ones, old lift-by-one entries can have the same
            # indices as this invocation. The table must start cold.
            memo = b''.join(struct.pack('<6Q', 2600000 + 6*i, 0, 0, 1, 2600000, 0)
                            for i in range(16384))
            # Below word 262144 the guest maps RAM at DATA_PA, not BIG_PA.
            spans += [(0x80100000 + 8*75000, b'\xff' * (8*25000)),
                      (native.address(2500100), memo),
                      (native.address(16610000), b'\xff' * (8*150000))]
        loaders = []
        for i, (address, contents) in enumerate(spans):
            file = tmp/f'input{i}'
            file.write_bytes(contents)
            loaders += ['-device', f'loader,file={file},addr={address},force-raw=on']
        with halted(guest, tmp, loaders, expected_spans=spans) as dump:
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

    # The first node here is Prop. A stale lift-by-one entry for h's type
    # would let a proof of P -> P masquerade as a proposition.
    check(guest, parse(b'def bad : forall (P : Prop) (h : P -> P), Prop '
                       b':= fun (P : Prop) (h : P -> P) => h'), 1, 0, poison=True)

    def theorem(name, params, goal, proof):
        return (b'theorem ' + name + b' : forall ' + params + b', ' + goal +
                b' by term fun ' + params + b' => ' + proof)

    # Same open body (Prop -> #2), different closed substitutions. Reusing
    # Box T for Box F would prove false from a tautology.
    box = (b'def Box : Prop -> Prop := fun (P : Prop) => Prop -> P\n'
           b'def T : Prop := forall (P : Prop), P -> P\n'
           b'def F : Prop := forall (P : Prop), P\n')
    both = b'(t : Box T) (f : Box F)'
    check(guest, parse(box + theorem(b'sub', both, b'Box F', b'f')), 4, 1)
    check(guest, parse(box + theorem(b'sub', both, b'Box F', b't')), 4, 0)

    # Reading h warms the rewrite of (#2 -> #5) at cut 0, lift 1. Under
    # one more binder the cached (#3 -> #6) would mean S -> Q. Under the
    # three nested binders #2 is bound, so shifting it would give Q -> P.
    params = b'(P : Prop) (Q : Prop) (R : Prop) (S : Prop) (h : R -> P)'
    warm = theorem(b'warm', params, b'R -> P', b'h') + b'\n'
    nested = b'forall (Q : Prop) (R : Prop) (S : Prop), '
    for args, right, wrong in (
        (params + b' (X : Prop)', b'R -> P', b'S -> Q'),
        (b'(P : Prop) (h : ' + nested + b'R -> P)', nested + b'R -> P', nested + b'Q -> P'),
    ):
        check(guest, parse(warm + theorem(b'again', args, right, b'h')), 2, 1)
        check(guest, parse(warm + theorem(b'again', args, wrong, b'h')), 2, 0)
    print('PASS: cold rewrite table and distinct substitution, lift and cutoff keys')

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

    # A raw, well-scoped stream can require more than 2333334 *distinct*
    # canonical nodes over its lifetime. Each step substitutes a fresh
    # closed type into a 256-arrow family, discards the result via K, and
    # retains a different type. Earlier declarations must stay transparent
    # across repeated collections. No test-only limit or opcode is used.
    sort, prop, bind, pi = (0, 1), (0, 0), (3, 0), (4, 0)
    lam, app, commit = (5, 0), (6, 0), (7, 0)
    width = 256
    actions = list(unit)  # type T = Prop (global 1)
    # expand : Type -> Type := fun (P : Type) => P -> ... -> P
    actions += [sort, bind, sort, pi, sort, bind]
    for i in range(width):
        actions += [(1, i+1), bind]
    actions += [(1, width+1)] + [pi]*width + [lam, commit]
    # K : Type -> Type -> Type := fun (P Q : Type) => Q
    actions += [sort, bind, sort, bind, sort, pi, pi, sort, bind, sort, bind,
                (1, 1), lam, lam, commit]
    prev = 1
    for index in range(4, 10004):
        # T' : Type := K (expand T) (T -> Prop)
        actions += [sort, (2, 3), (2, 2), (2, prev), app, app,
                    (2, prev), bind, prop, pi, app, commit]
        prev = index
    # Recompute an old root, demanding exact pointer equality with the
    # remapped global. Using the adjacent type instead must be rejected.
    for old, ok in ((5001, 1), (5002, 0)):
        final = [(2, 5000), bind, prop, pi, bind, (2, old), pi,
                 (2, 5001), bind, (1, 1), lam, commit]
        check(guest, frame(*actions, *final), 10004, ok, large=True, poison=True)
    print('PASS: repeated compaction, exact moved type, distinct neighbor rejected')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        test(Path(work).resolve())
