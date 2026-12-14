# /// script
# dependencies = ["numpy"]
# ///
"""Independently replay reported solutions using widened arithmetic."""
from pathlib import Path
import numpy as np


def gate(op, x, y):
    if op == 'avgub':
        return (x+y+1)//2
    if op == 'subusb':
        return np.maximum(x-y, 0)
    if op == 'addusb':
        return np.minimum(x+y, 255)
    if op == 'maxub':
        return np.maximum(x, y)
    if op == 'or':
        return x | y
    if op in ('maxsb', 'minsb'):
        f = np.maximum if op == 'maxsb' else np.minimum
        return f(x ^ 128, y ^ 128) ^ 128
    raise ValueError(op)


q = np.arange(256, dtype=np.int16)[:, None]
r = q.T
carry = (q >= 224) | (r >= 240)
rows = Path(__file__).with_name('results.txt').read_text().splitlines()[4:]
assert len(set(rows)) == len(rows) == 420
for row in rows:
    masked, merge, a, i, b, j, bits = row.split()
    actual = gate(merge, gate(a, q, int(i)), gate(b, r, int(j)))
    mismatch = actual ^ (255*carry)
    valid = 255 ^ int(np.bitwise_or.reduce(mismatch, axis=None))
    assert valid == int(bits) != 0, row
    exact = valid.bit_count() == 1 and np.all(actual == valid*carry)
    assert masked == str(not exact), row
print(len(rows), 'candidates checked on all 65536 byte pairs')
