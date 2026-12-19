"""Compare RV64 term.form heaps with the flat KernelLevel.Frame.check model."""
import importlib
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from rv64_guest import halted

native = importlib.import_module('native-build')


def address(word):
    return 0x80100000 + 8 * word if word < 262144 else native.address(word)


def test(tmp):
    lines = subprocess.check_output(
        ['lake', 'env', 'lean', '--run', 'scripts/KernelLevelReplay.lean'],
        cwd=native.ROOT, text=True).splitlines()
    wire, fields, cache, pool, *tails = (tuple(map(int, row.split())) for row in lines)
    if (len(fields) != 26 or not wire or len(wire) % 2 or len(cache) != 5 or len(pool) != 2320 or
            len(tails) != 7 or any(not t or len(t) % 2 for t in tails)):
        raise AssertionError('malformed level regression data')
    guest = native.kernel('term', native.ROOT / 'bootstrap/native.elf', tmp)
    for i, extra in enumerate([(), *tails]):
        work = tmp / f'case{i}'
        work.mkdir()
        replay(guest, work, wire + extra, fields, cache, pool, bool(extra))
    print(f'PASS: {len(fields)//2} RV64 declarations, level cache, {len(pool)} pool words, '
          f'{len(fields)} global sort fields and {len(tails)} failed tails preserving prior rows')


def replay(guest, tmp, wire, fields, cache, pool, rejected):
    # Poison status, cache, globals including the next row, stack and table space.
    frame = struct.pack(f'<5Q{len(wire)}Q', native.MAX_TEXT, 0, 0xffff, 0xffff,
                        len(wire) // 2, *wire)
    spans = [(address(native.TXT - 4), frame), (address(9911), b'\xff' * 40),
             (address(10000), b'\xff' * (8 * (len(fields) + 2))),
             (address(16760000), b'\xff' * (8 * (144 + len(pool))))]
    loaders = []
    for i, (base, data) in enumerate(spans):
        path = tmp / f'span{i}'
        path.write_bytes(data)
        loaders += ['-device', f'loader,file={path},addr={base},force-raw=on']
    with halted(guest, tmp, loaders, expected_spans=spans) as dump:
        def words(start, size):
            data = dump(address(start), 8 * size, f'words{start}')
            return struct.unpack(f'<{size}Q', data)

        def check(start, expected):
            for offset, (actual, want) in enumerate(zip(words(start, len(expected)), expected)):
                if actual != want:
                    raise AssertionError(f'word {start+offset}: got {actual}, expected {want}')

        check(native.TXT - 2, (len(fields) // 2 + int(rejected), int(not rejected)))
        check(10000 + len(fields), (2**64 - 1,) * 2)
        check(9911, cache)
        check(16760144, pool)
        # Both slots of each declaration must point at sort nodes, not
        # merely compare equal to each other or reuse a wrong level.
        slots = words(10000, len(fields))
        if slots[:2] != slots[16:18] or slots[:2] != slots[20:22] or slots[22:24] != slots[24:26]:
            raise AssertionError('transparent global changed its canonical sort pair')
        for ptr, level in zip(slots, fields):
            if not 2600000 <= ptr < 16600000 or (ptr - 2600000) % 6:
                raise AssertionError(f'invalid sort pointer: {ptr}')
            check(ptr, (0, level, 0))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        test(Path(work).resolve())
