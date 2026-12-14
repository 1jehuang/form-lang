import unittest

from matrix_bounds import band_cells, row_count


def distance(a, b):
    row = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        prev, row = row, [i]
        for j, y in enumerate(b, 1):
            row.append(min(prev[j] + 1, row[-1] + 1, prev[j-1] + (x != y)))
    return row[-1]


class MatrixBounds(unittest.TestCase):
    def test_crossing_edges(self):
        for n in range(3, 10):
            for m in range(n, 12):
                self.assertEqual(band_cells(n, m), row_count(n, m))
                # Direct witnesses for all alignable positions. Equal lengths
                # additionally need an adjacent edge with a second match.
                for i in range(n):
                    for j in range(i, i + max(m-n, int(i+1 < n)) + 1):
                        a, b = [2]*n, [3]*m
                        if m == n and i != j:
                            k = 0 if i else 1
                            a[k] = b[k+1] = 4
                        for x in (0, 1):
                            for y in (0, 1):
                                a[i], b[j] = x, y
                                self.assertEqual(distance(a, b), m - int(x == y))
