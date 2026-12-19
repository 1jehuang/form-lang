"""Compare one fresh RV64 term.form heap with FormLang.KernelLevel.run."""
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
    wire, fields, cache, pool = (tuple(map(int, row.split())) for row in lines)
    if not fields or len(fields) % 2 or len(wire) % 2 or len(cache) != 5 or not pool or len(pool) % 80:
        raise AssertionError('malformed level regression data')
    guest = native.kernel('term', native.ROOT / 'bootstrap/native.elf', tmp)
    # Poison the status, cache, stack, temporary and table space before boot.
    frame = struct.pack(f'<5Q{len(wire)}Q', native.MAX_TEXT, 0, 0xffff, 0xffff,
                        len(wire) // 2, *wire)
    spans = [(address(native.TXT - 4), frame), (address(9911), b'\xff' * 40),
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

        check(native.TXT - 2, (len(fields) // 2, 1))
        check(9911, cache)
        check(16760144, pool)
        # Both slots of each declaration must point at sort nodes, not
        # merely compare equal to each other or reuse a wrong level.
        for ptr, level in zip(words(10000, len(fields)), fields):
            if not 2600000 <= ptr < 16600000 or (ptr - 2600000) % 6:
                raise AssertionError(f'invalid sort pointer: {ptr}')
            check(ptr, (0, level, 0))
    print(f'PASS: {len(fields)//2} RV64 declarations, level cache, {len(pool)} pool words and all global sorts')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        test(Path(work).resolve())
