"""Exhaustive single-bit depth check for a fixed carry-add prefix."""

# Independent Boolean inputs P, E (including HN), M, S. Bit i of each
# truth table holds the output on row i = P + 2*E + 4*M + 8*S.
P, E, M, S = 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00
ONES = 0xFFFF
U = P & E
XH = (S ^ P) | E
PH = M | (ONES ^ (P | XH))
MH = P & XH


def grow(previous):
    """One parallel level. Include all ordered operand pairs for ANDNOT."""
    tables = previous.copy()
    for a in previous:
        for b in previous:
            tables.update((a & b, a | b, a ^ b, ~a & b))
    return tables


def check():
    # U = P & E is available at level one. S = P + U (lane arithmetic)
    # becomes available at level two. No other arithmetic is admitted.
    zero = {P, E, M, 0, ONES}
    one = grow(zero)
    two = grow(one) | {S}
    three = grow(two)
    print('Tables at depths <= 0,1,2,3:', *map(len, (zero, one, two, three)))
    assert PH not in three and MH not in three
    # Joint witness. Both final ORs have inputs available by level three.
    pos = ~S & (ONES ^ (P | E))
    neg = ~S & P
    assert {pos, neg, M, U} <= three
    assert (pos | M, neg | U) == (PH, MH)


if __name__ == '__main__':
    check()
