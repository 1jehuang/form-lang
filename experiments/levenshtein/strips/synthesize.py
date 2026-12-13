"""Synthesize minimal row transducers directly from the edit grid, not Myers."""
from itertools import product
import sys


def transition(horizontal, symbol):
    # Absolute upper edge from the northwest origin. Only the bottom
    # differences and the last vertical survive a strip transition.
    v, mask = symbol
    north, south = 0, v
    out = []
    for j, h in enumerate(horizontal):
        diag, north = north, north + h
        new = min(diag + 1 - ((mask >> j) & 1), north + 1, south + 1)
        out.append(new - south)
        south = new
    return tuple(out), south - north


def classes(rows):
    ids = {}
    return [ids.setdefault(r, len(ids)) for r in rows]


def synthesize(width, masks):
    states = list(product((-1, 0, 1), repeat=width))
    ids = {s: i for i, s in enumerate(states)}
    symbols = list(product((-1, 0, 1), masks))
    table = [[(ids[t], y) for x in symbols for t, y in [transition(s, x)]]
             for s in states]
    # Distinguish states by output streams up to increasing suffix lengths.
    group = [0] * len(states)
    growth = []
    while True:
        nxt = classes(tuple((group[t], y) for t, y in row) for row in table)
        if group == nxt:
            break
        group = nxt
        growth.append(len(set(group)))
    print(width, 'masks', len(masks), 'distinguishable', growth, file=sys.stderr)
    return table, group


def carry_cuts(table):
    # All binary quotients of the incoming state. Each input symbol must
    # induce a well-defined kill, propagate or generate on the quotient.
    for code in range(1, 1 << (len(table) - 1)):  # last state fixed at 0
        bit = lambda i: (code >> i) & 1
        for column in zip(*table):
            pairs = {(bit(i), bit(t)) for i, (t, _) in enumerate(column)}
            if len(pairs) != 2 or pairs == {(1, 0), (0, 1)}:
                break
        else:
            yield [i for i in range(len(table)) if bit(i)]


def main():
    for masks in ([0, 1, 2], [0, 3]):  # different vs repeated text bytes
        table, group = synthesize(2, masks)
        cuts = list(carry_cuts(table))
        print('binary carry cuts:', cuts, file=sys.stderr)
        assert cuts == [[0, 1, 2]] and len(set(group)) == 9
    for width in range(1, 6):
        table, group = synthesize(width, range(1 << width))
        assert group == list(range(3**width))
        # Low byte: next state. High byte: biased vertical difference.
        print(f'constexpr unsigned short strip{width}[] = {{')
        for row in table:
            print(','.join(str(t + 256 * (y + 1)) for t, y in row) + ',')
        print('};')


if __name__ == '__main__':
    main()
