"""Search for a repeated-block obstruction, then realize it on actual words."""
from itertools import product
from synthesize import transition


def separator():
    # Start after matching both text bytes. Isolate a marker by matching
    # neither byte in +1 filler. Require the same probe to distinguish one
    # occurrence from two, even after two neutral padding positions.
    start = (-1, -1)
    filler = (1, 0)
    for marker, probe in product(product((0, 1), (0, 1, 2)), repeat=2):
        def block(state):
            for symbol in [filler, filler, marker, filler, filler]:
                state, _ = transition(state, symbol)
            return state
        first = block(start)
        second = block(first)
        if transition(first, probe)[1] != transition(second, probe)[1]:
            yield marker, probe


def column(pattern, text):
    row = list(range(len(pattern)+1))
    for c in text:
        new = [row[0]+1]
        for j, b in enumerate(pattern):
            new.append(min(new[-1]+1, row[j+1]+1, row[j]+(b != c)))
        row = new
    return [b-a for a, b in zip(row, row[1:])]


def check():
    assert ((0, 0), (1, 2)) in set(separator())
    for n in [1, 2, 3, 8, 16, 64, 750]:
        pad = 'b' * n
        for count in (1, 2):
            pattern = 'bbxy' + pad + (pad + 'a' + pad)*count + pad + 'y'
            assert column(pattern, 'aa') == [0, 0] + [int(c != 'a') for c in pattern[2:]]
            assert column(pattern, 'aaxy')[-1] == 2-count


if __name__ == '__main__':
    check()
