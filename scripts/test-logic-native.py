"""Compare RV64 logic frames to the reference, then run the deduction guest."""
from contextlib import contextmanager
import os
from pathlib import Path
import re
import runpy
import struct
import tempfile

from form_logic import logical_frame
from rv64_guest import halted


ROOT = Path(__file__).resolve().parents[1]
COMPILER = ROOT/'bootstrap/native.elf'
native = runpy.run_path(str(ROOT/'scripts/native-build.py'))
address = native['address']


@contextmanager
def guest(image, word, data):
    with tempfile.TemporaryDirectory(dir=image.parent) as work:
        tmp = Path(work)
        snapshot = tmp/'input'
        snapshot.write_bytes(data)
        base = address(word)
        loaders = ['-device', f'loader,file={snapshot},addr={base},force-raw=on']
        with halted(image, tmp, loaders, expected_input=(base, data)) as dump:
            yield dump


def reference(statement, proof):
    induction = re.fullmatch(rb'induction\s+([A-Za-z_]\w*)\s*;\s*(.+)', proof)
    if induction:
        return logical_frame(statement, induction[2], induction[1])
    return logical_frame(statement, proof)


def test(root):
    parser = native['kernel']('logic_source', COMPILER, root)
    checker = native['kernel']('logic', COMPILER, root)

    def parse(text, error=0):
        # Poison both status words to catch missing stores on either path.
        data = b'\xff'*16 + native['widen'](text)
        with guest(parser, 524286, data) as dump:
            code, count = struct.unpack('<2Q', dump(address(524286), 16, 'status'))
            assert code == error, (text[:120], code, error)
            if error:
                assert count == 0, (text[:120], count)
                return
            assert 0 < count <= 1500000, count
            return dump(address(1048576), count*8, 'frame')

    def compare(statement, proof, verdict=None):
        frame = parse(statement + b'\n' + proof)
        assert frame == reference(statement, proof), (statement[:120], proof[:120])
        if verdict is not None:
            # Relocate the whole frame without fixing up any pointers.
            with guest(checker, 524287, b'\xff'*8 + frame) as dump:
                result, = struct.unpack('<Q', dump(address(524287), 8, 'verdict'))
                assert result == verdict, (statement[:120], proof[:120], result)

    def reject(statement, proof, code=1):
        try:
            reference(statement, proof)
        except ValueError:
            parse(statement + b'\n' + proof, code)
        else:
            raise AssertionError(f'reference accepted {statement[:80]!r} with {proof[:80]!r}')

    for statement, proof in (
        (b'A & B -> B & A', b'intro; cases 1; split; exact 3; exact 2'),
        (b'A & B & C -> A & (B & C)', b'intro; exact 00001'),
        (b'(A -> B -> C) -> A -> B -> C', b'intro; intro; intro; mp 1 2; apply 4; exact 3'),
        (b'(forall i.P[i])->forall j. P[j]', b'intro; exact 1'),
        (b'(forall i. P[i]) -> forall j. P[j] & P[j]',
         b'intro; generalize k; split; at 1 k; exact 2; at 1 k; exact 2'),
        (b'(forall i. P[i]) & (forall j. P[j] -> Q[j]) -> (forall x.Q[x]) & (forall y.Q[y])',
         b'intro; cases 1; split; generalize x; at 2 x; at 3 x; apply 5; exact 4; '
         b'generalize y; at 2 y; at 3 y; apply 5; exact 4'),
        # A prefixed logical import with a renamed index.
        (b'(forall i. P[i] -> P[i]) -> forall k. P[k] -> P[k]',
         b'intro;generalize _7;at 00001 _7;exact 2'),
        (b'forall forall. Holds[] & (P[forall] -> P[forall])',
         b'generalize generalize; split; intro; exact 1; intro; exact 1'),
        (b'Holds [ X, Y ] -> Holds[X] & Holds[Y]',
         b'induction X; split; intro; split; intro; exact 2; exact 1; intro; intro; '
         b'cases 2; mp 1 4; cases 5; split; split; exact 3; exact 6; exact 7'),
        (b'forall i. Holds[X] -> P[i] -> P[i]',
         b'induction\tX ;split; generalize a; intro; intro; exact 2; '
         b'intro; generalize b; intro; intro; exact 3'),
    ):
        compare(statement, proof, 1)

    for statement, proof in (
        (b'A -> A', b'intro; exact 99999'),
        (b'A -> A', b'intro; exact 0'),
        (b'A & B & C -> (A & B) & C', b'intro; exact 1'),
        (b'(forall i. P[i]) -> forall j. Q[j]', b'intro; exact 1'),
        (b'forall i. P -> P[i]', b'generalize x; intro; exact 1'),
        (b'((forall x. P[x]) -> A) -> forall y. P[y] -> A',
         b'intro; generalize a; intro; apply 1; generalize b; exact 2'),
        # An index from a sibling is earlier in the proof, but not in scope.
        (b'(forall i. A) -> (forall j. A) & A',
         b'intro; split; generalize x; at 1 x; exact 2; at 1 x; exact 2'),
        (b'Holds[X,Y] -> Holds[Y,X]', b'intro; exact 1'),
        (b'X -> Holds[X]', b'intro; exact 1'),
        (b'Unit -> Holds[]', b'intro; intro; exact 1'),
        (b'Head -> Holds[X]', b'induction X; split; intro; intro; exact 2; '
         b'intro; intro; split; exact 2; apply 1; exact 2'),
    ):
        compare(statement, proof, 0)
    print('PASS: exact logic frames, quantified indices, ledger induction and native verdicts')

    for statement, code in (
        (b'', 1), (b'A B', 1), (b'A - > A', 1), (b'A &', 1), (b'(A -> A', 2),
        (b'forall . P', 5), (b'forall i. forall j. P[j]', 5), (b'forall i P[i]', 1),
        (b'P[i]', 6), (b'forall i. P[j]', 6), (b'forall i. P[i,j]', 6),
        (b'Holds[X,]', 7), (b'Holds[1]', 7), (b'Holds[X', 1),
    ):
        reject(statement, b'intro', code)
    for proof in (b'', b'intro;', b'split 1', b'exact', b'exact 000001', b'mp 1',
                  b'cases -1', b'apply 1x', b'use earlier; intro', b'intro; induction X; split',
                  b'generalizX k', b'generalizeX k', b'inductionX X; intro'):
        reject(b'A', proof)
    for proof in (b'at 1 k', b'generalize 1', b'generalize k; at 1k',
                  b'generalize k; at 100000 k', b'generalize k; at 1 k extra'):
        reject(b'forall i. P[i]', proof, 4)
    reject(b'A', b'generalize k; generalize k', 3)
    reject(b'Holds[X,X]', b'induction X; split', 8)
    reject(b'Holds[Y,X]', b'induction X; split', 8)
    reject(b'X & Holds[Y]', b'induction X; split', 9)
    for text in (b'', b'A intro', b'A\nintro\nintro', b'\xff\nintro'):
        parse(text, 1)
    print('PASS: logic syntax, freshness, induction and transport rejection controls')

    for left, right in ((b'(', b')'), (b'A -> ', b''), (b'A & ', b'')):
        compare(left*128 + b'A' + right*128, b'intro')
        reject(left*129 + b'A' + right*129, b'intro')
    steps = b'intro;'*8191 + b'intro'
    compare(b'A', steps)
    reject(b'A', steps + b';intro')
    # 40 original nodes times (6249 indices + 1) exactly exhausts the cap.
    indexed = b'forall i. ' + b' & '.join([b'P[i]']*38)
    proof = b';'.join(b'generalize x%d' % i for i in range(6249))
    compare(indexed, proof)
    reject(indexed, proof + b';generalize extra')
    # Reuse a large tree of list suffixes, all sharing the same left key.
    ledger = b'Holds[' + b'X,'*65499 + b'X]'
    compare(ledger + b'->' + ledger, b'intro; exact 1', 1)

    def tree(items):
        if len(items) == 1:
            return items[0]
        mid = len(items)//2
        return b'(' + tree(items[:mid]) + b'&' + tree(items[mid:]) + b')'

    # A balanced conjunction allocates leaf i at postorder slot 2i-popcount(i).
    # These 4000+ distinct implications share the same a+2b. A linear hash
    # chain with a collision budget rejected this otherwise in-bounds proof.
    atoms = {2*i - i.bit_count(): b'P%d' % i for i in range(16384)}
    pairs = [b'(' + atoms[32768-2*i] + b'->' + atom + b')'
             for i, atom in atoms.items() if 32768-2*i in atoms]
    compare(tree(list(atoms.values())) + b'->' + tree(pairs) + b'-> A -> A',
            b'intro; intro; intro; exact 3', 1)
    longest = b'X'*(262144 - len(b'\nintro'))
    compare(longest, b'intro')
    parse(longest + b'X\nintro', 1)
    print('PASS: exact and overflowing depth, tactic, indexed DAG and input limits')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        test(Path(work).resolve())
