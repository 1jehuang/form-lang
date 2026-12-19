"""Run adversarial symbolic-level frames in the unchanged RV64 term checker."""
import importlib
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from rv64_guest import halted

native = importlib.import_module('native-build')
address = importlib.import_module('test-kernel-level').address
POISON = 2**64 - 1
STACK, POOL, END = 16760000, 16760144, 16777216

# Name -> (committed rows, acceptance bit, interned tables). Require the
# actual boundaries, not merely agreement between two shortened fixtures.
CASES = {
    'continued': (2, 1, 3),
    'interrupted': (1, 0, 2),
    'forged-pointer': (1, 0, 2),
    'full-hit': (72, 1, 213),
    'full-new': (71, 0, 213),
    'full-variable': (71, 0, 213),
    'last-word': (2, 1, 13),
    'last-word-swap': (2, 0, 13),
}


def fixtures():
    lines = subprocess.check_output(
        ['lake', 'env', 'lean', '--run', 'scripts/KernelLevelRamReplay.lean'],
        cwd=native.ROOT, text=True).splitlines()
    if len(lines) != 5 * len(CASES):
        raise AssertionError('unexpected RAM fixture count')
    for i, (name, (rows, accept, tables)) in enumerate(CASES.items()):
        label, *data = lines[5*i:5*i+5]
        wire, fields, cache, tail = (tuple(map(int, line.split())) for line in data)
        if (label != name or not wire or len(wire) % 2 or len(fields) != 2 * rows or
                len(cache) != 5 or cache[-1] != POOL + 80 * tables or
                len(tail) != cache[-1] - STACK):
            raise AssertionError(f'{name}: malformed RAM fixture')
        yield name, (rows + 1 - accept, accept), wire, fields, cache, tail


def replay(guest, tmp, name, status, wire, fields, cache, tail):
    tmp.mkdir()
    frame = struct.pack(f'<5Q{len(wire)}Q', native.MAX_TEXT, 0, POISON, POISON,
                        len(wire)//2, *wire)
    spans = [(address(native.TXT-4), frame), (address(9911), b'\xff' * (8 * 6)),
             (address(10000), b'\xff' * (8 * (len(fields) + 2))),
             (address(STACK), b'\xff' * (8 * (END - STACK)))]
    loaders = []
    for i, (base, data) in enumerate(spans):
        path = tmp / f'span{i}'
        path.write_bytes(data)
        loaders += ['-device', f'loader,file={path},addr={base},force-raw=on']
    with halted(guest, tmp, loaders, expected_spans=spans) as dump:
        def words(start, count):
            data = dump(address(start), 8 * count, f'words{start}')
            return struct.unpack(f'<{count}Q', data)

        def check(start, expected):
            actual = words(start, len(expected))
            for offset, (got, want) in enumerate(zip(actual, expected)):
                if got != want:
                    raise AssertionError(f'{name}: word {start+offset}: {got} != {want}')

        check(native.TXT-2, status)
        check(9911, cache + (POISON,))
        # Stack, temporary, entire pool and *all* untouched tail words,
        # including the final 32 words that never constitute another slot.
        check(STACK, tail + (POISON,) * (END - STACK - len(tail)))
        check(10000 + len(fields), (POISON, POISON))
        slots = words(10000, len(fields))
        for ptr, level in zip(slots, fields):
            if not 2600000 <= ptr < 16600000 or (ptr - 2600000) % 6:
                raise AssertionError(f'{name}: bad global Sort pointer {ptr}')
            check(ptr, (0, level, 0))
        if name == 'full-hit' and slots[-4:-2] != slots[-2:]:
            raise AssertionError('full-pool hit changed the canonical pair')
        if name.startswith('last-word'):
            for x, y in zip(fields[:2], fields[2:]):
                diff = [q for q, (a, b) in enumerate(zip(words(x, 80), words(y, 80))) if a != b]
                if diff != [79]:
                    raise AssertionError(f'{name}: differing offsets {diff}, expected [79]')


def test(tmp):
    guest = native.kernel('term', native.ROOT / 'bootstrap/native.elf', tmp)
    for i, case in enumerate(fixtures()):
        replay(guest, tmp / str(i), *case)
    print(f'PASS: {len(CASES)} RV64 level RAM frames, full pool hit/misses, final-word '
          f'contrast, malformed extensions and {END - STACK} checked tail words per halt')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        test(Path(work).resolve())
