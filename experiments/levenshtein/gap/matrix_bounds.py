"""Reproduce scalar circuit bounds for the filmed matrix, not native timings."""
import ast
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys


def band_cells(a, b):
    # Ordered positive lengths. Each excluded corner has rows 1,...,k-1.
    k = (a + 1) // 2
    return a * b - k * (k - 1)


def row_count(a, b):
    # Independent count using the two inequalities in MatrixBand.cost.
    left, right = a // 2, b - (a + 1) // 2
    return sum(min(b, i + right) - max(1, i - left) + 1
               for i in range(1, a + 1))


def report(path):
    words = sorted(path.read_bytes().split(), key=len)
    digest = sha256(b'\n'.join(words)).hexdigest()
    if digest != '9e13d68cf76eb975837518925e04914b71585beb6674081de9b72881c5dfde41':
        raise ValueError('expected the pinned 72-word video fixture')
    lengths = list(map(len, words))
    src = Path(__file__).resolve().parents[3] / 'FormLang/Experiments/MatrixReads.lean'
    shape = src.read_text().split('def shape72')[1].split(':=')[1].split(' : List Nat')[0]
    assert lengths == ast.literal_eval(shape.strip()[1:])
    pairs = list(combinations(lengths, 2))
    assert all(band_cells(a, b) == row_count(a, b) for a, b in pairs)
    full = sum(a * b for a, b in pairs)
    band = sum(band_cells(a, b) for a, b in pairs)
    merges = sum(lengths) - 1
    assert min(lengths) >= 3
    lower = merges + len(pairs)
    print('Scalar circuit gates (upper bars relative to baseline)')
    for name, count in [('Original', 6 * full), ('Factored', 5 * full), ('Banded', 5 * band)]:
        print(f'{name:10} {"█" * round(36 * count / (6 * full)):36} {count:12,}')
    print(f'Lower: {merges:,} → {lower:,}   Retained cells: {band:,}')
    print(f'Upper reduction: {1 - 5 * band / (6 * full):.2%}   Upper/lower: {5 * band / lower:,.2f}')


if __name__ == '__main__':
    report(Path(sys.argv[1]))
