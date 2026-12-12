"""Independent allocator oracle for the native x86-64 SysV object."""
from ctypes import CDLL, addressof, c_uint64, sizeof
from pathlib import Path
import random
import sys

U = c_uint64
MAX = (1 << 64) - 1


def scenarios():
    for start, size in [(0, 0), (0, MAX), (MAX, 0), (MAX - 1, 1),
                        (1 << 63, (1 << 63) - 1), (4096, 3 * 4096)]:
        yield start, size, (MAX, size + 1 if size < MAX else 0, 0, size, 1)
    rng = random.Random(20261212)
    for _ in range(1000):
        start = rng.getrandbits(64)
        size = rng.randrange(MAX - start + 1)
        yield start, size, [rng.getrandbits(rng.randrange(65)) for _ in range(16)]


def check(path):
    carve = CDLL(str(Path(path).resolve())).form_carve
    carve.restype = None
    carve.argtypes = [U] * 5
    count = 0
    for start, size, requests in scenarios():
        expected = [11, start, 22, size, 33, MAX, 44, 2, 55]
        mem = (U * len(expected))(*expected)
        base = addressof(mem) // sizeof(U)
        for n in requests:
            ok = n <= size
            if ok:
                expected[5] = start
                start += n
                size -= n
            expected[1], expected[3], expected[7] = start, size, int(ok)
            carve(base + 1, base + 3, n, base + 5, base + 7)
            if list(mem) != expected:
                raise SystemExit(f'carve #{count} n={n}: got {list(mem)}, want {expected}')
            count += 1
    print(f'carve: {count} native calls, boundary values and canaries matched')


if __name__ == '__main__':
    check(sys.argv[1])
