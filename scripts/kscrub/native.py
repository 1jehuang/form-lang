"""Pin the object text independently and exercise its actual SysV symbol."""
from ctypes import CDLL, addressof, c_uint64
from pathlib import Path
import random
import sys

out, gp = Path(sys.argv[1]), int(sys.argv[2])
expected = (bytes.fromhex('5355415441554156415749bf') + gp.to_bytes(8, 'little') +
            bytes.fromhex('48b80100000000000000 49ba0000000000000000 4e8d1c16 4a8d1c17 '
                          '4d85db 0f8420000000 4d8d34df 4d8916 488d1c03 4d89de '
                          '4531ed 4929c6 4d0f42f5 4d89f3 e9d7ffffff 415f415e415d415c5d5bc3'))
if (out / 'text').read_bytes() != expected:
    raise SystemExit('unexpected form_scrub machine code')

scrub = CDLL(str((out / 'kernel.so').resolve())).form_scrub
scrub.argtypes = [c_uint64, c_uint64]
scrub.restype = None
rng = random.Random(20261212)
MAX = 2**64 - 1


def check(n, offset, shift=0, delta=0):
    size = offset + n + 17
    initial = [rng.getrandbits(64) | 1 for _ in range(size)]
    mem = (c_uint64 * size)(*initial)
    base, rem = divmod(addressof(mem) - gp, 8)
    if rem:
        raise RuntimeError('unaligned test allocation')
    want = initial.copy()
    want[offset:offset+n] = [0] * n
    # Reuse the same allocation after distinct private histories, then repeat.
    for payload in (initial[offset:offset+n], [MAX]*n, [1 << 63]*n, [0]*n):
        mem[offset:offset+n] = payload
        scrub(base + offset + shift, n + delta)
        if list(mem) != want:
            j = next(i for i in range(size) if mem[i] != want[i])
            raise AssertionError(f'n={n} offset={offset} mismatch at word {j}')


# Negative controls: the same oracle must reject real under/over/shifted calls.
for shift, delta in [(0, -1), (0, 1), (-1, 0), (1, 0), (0, -8)]:
    try:
        check(8, 16, shift, delta)
    except AssertionError:
        continue
    raise SystemExit(f'undetected incorrect call {shift=} {delta=}')

scrub(0, 0)  # no dereference even without a supplied allocation
lengths = [0, 1, 2, 7, 8, 9, 63, 64, 65, 511, 512, 513, 4097, 65537]
lengths.extend(rng.randrange(2049) for _ in range(256))
for n in lengths:
    check(n, rng.randrange(1, 65))
print(f'GP={gp}: {len(expected)} bytes matched, {4*len(lengths)+1} native calls passed, '
      '5 bad calls rejected')
