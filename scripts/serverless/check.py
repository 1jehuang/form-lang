"""Native differential and reuse controls. Run with assertions enabled."""
import random
import sys
from pathlib import Path
from local import Lane, Reply, LIMIT, MAX

if not __debug__:
    raise RuntimeError('test requires assertions')
lib = Path(sys.argv[1])
rng = random.Random(17)
a = Lane(lib, 1_000_000)
b = Lane(lib, 1_000_000)
solo = Lane(lib, 1_000_000)
for i in range(2048):
    raw = bytes(rng.randrange(3) for _ in range(i % 257))
    x = i % 256
    if i % 9 == 0 and raw:
        raw = raw[:-1] + b'\xff'
    expected = (Reply('invalid') if 255 in raw else
                Reply('result', (x + raw.count(1) - raw.count(2)) % 256))
    # The next user of an arena must not observe stale contents past the request.
    a._mem[:] = [MAX] * LIMIT
    assert b.submit(i, 255 - x, b'\x02') == Reply('result', (254 - x) % 256)
    assert a.submit(i, x, raw) == solo.submit(i, x, raw) == expected
    assert not any(a._mem) and not any(b._mem)
    assert (a.epoch, a.fuel) == (solo.epoch, solo.fuel)
    assert a.submit(i, x, raw) == Reply('rejected')
assert a._lib.form_invoke(1, a._base, LIMIT, 0).ok == 0
c = Lane(lib, 1)
assert c.submit(0, 0, bytes(257)) == Reply('rejected')
assert c.submit(0, 0, bytes(2)) == Reply('rejected')
assert c.submit(0, 0, b'', True) == Reply('cancelled')
assert c.submit(0, 0, b'') == Reply('rejected')
assert c.submit(1, 0, b'\x02') == Reply('result', 255)
assert c.submit(2, 1, b'\x01') == Reply('rejected')
assert c.submit(2, 256, b'') == Reply('rejected')
c.epoch = MAX
assert c.submit(MAX, 0, b'') == Reply('rejected')
print('2048 paired tenant histories, native VM, replay, quota, cancellation and reset passed')
