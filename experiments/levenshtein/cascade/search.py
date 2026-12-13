"""Synthesize depth-limited inputs to a second ripple carry from the edit grid."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'strips'))
from synthesize import transition


def inputs():
    # First column's incoming difference h and class bit x = match or v < 0.
    # Determine the carry of column two directly from the two-cell oracle.
    rows = {}
    for h, v, e1, e2 in product(range(-1,2), range(-1,2), range(2), range(2)):
        key = (h != 1, h == -1, bool(e1 or v < 0), bool(e2))
        out = tuple(transition((h, -cin), (v, e1+2*e2))[0][1] == -1 for cin in (0,1))
        assert rows.setdefault(key, out) == out
    assert len(rows)==12
    return rows


def bits(column):
    return sum(int(x)<<i for i,x in enumerate(column))


def search():
    rows = inputs()
    g, possible = map(bits, zip(*rows.values()))
    a,b,x,e = map(bits, zip(*rows))
    ones = (1 << len(rows))-1
    known = {a:'A', b:'B', x:'X', e:'E', 0:'0', ones:'1'}
    # ADD carry-out is (l & r) | ((l | r) & carry-in). The second
    # operand is determined by the first, up to swapping operands.
    for depth in range(3):
        pairs = [(l,r) for l in known for r in known if l<=r and
                 l&r == g and l|r == possible]
        print(depth,len(known),[(known[l],known[r]) for l,r in pairs])
        if depth == 2:
            q = ~b & x
            assert len(pairs)==1 and set(pairs[0])=={a & ~q, (a & e) & ~q}
            break
        assert not pairs
        for l,r in product(list(known), repeat=2):
            for op,y in [('AND',l&r), ('OR',l|r), ('XOR',l^r), ('ANDNOT',~l&r)]:
                known.setdefault(y,f'{op}({known[l]},{known[r]})')


if __name__ == '__main__':
    search()
