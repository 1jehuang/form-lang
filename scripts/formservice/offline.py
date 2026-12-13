"""Static artifact rehearsal for an existing trusted checkout. Never boot or publish."""
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from review import archive
from snapshot import snapshot
from verify_tree import CHECKER, FILES, verify


def check(root, path, valid):
    result = subprocess.run([sys.executable, '-IB', 'scripts/kpages/check.py',
                             '--service-wire', path], cwd=root, capture_output=True,
                            timeout=30, env={'PATH': '/usr/bin'})
    if valid:
        expected = (b'0000000000201000 0000000000000001 000000000000002a \n'
                    b'0000000000202000 0000000000000001 00000000000000ff \n'
                    b'FORM BOOT DONE\n')
        if result.returncode or result.stdout != expected:
            raise RuntimeError('checker failed on staged known-answer image')
    elif result.returncode != 1 or result.stdout:
        raise RuntimeError('negative control did not fail closed')


def rehearsal():
    # Run only the compiled *checker*, on inert synthetic data, not guest code.
    with snapshot() as root, tempfile.TemporaryDirectory() as directory:
        image = (root / '.lake/serverless/paired.elf').read_bytes()
        if len(image) != 105836:
            raise RuntimeError('wrong template size')
        blob = bytearray(image)
        for start, value, op in [(0x8000, 41, 1), (0x12000, 0, 2)]:
            blob[start:start+2072] = struct.pack('<4Q', value, 1, 1, op).ljust(2072, b'\0')
        path = Path(directory).resolve() / 'input.elf'
        path.write_bytes(blob)
        check(root, path, True)
        for offset in (0x8008, 0x8010, 0x8019, 0x12018, 0x7008, 0xa008,
                       0x14028, 0x1383, 0x19034, 0x19050, 0x1cb0, 0x1640):
            bad = blob.copy()
            bad[offset] ^= 1
            path.write_bytes(bad)
            check(root, path, False)
        first, second = BytesIO(), BytesIO()
        digest = archive(root, first)
        if archive(root, second) != digest or first.getvalue() != second.getvalue():
            raise RuntimeError('non-reproducible review tree')
        pin = path.with_suffix('.test-pin')
        pin.write_text(digest + '\n', encoding='ascii')
        pin.chmod(0o444)
        verify(root, pin, os.geteuid())
        pin.chmod(0o600)
        pin.write_text(('1' if digest[0] == '0' else '0') + digest[1:] + '\n', encoding='ascii')
        pin.chmod(0o444)
        try:
            verify(root, pin, os.geteuid())
        except ValueError as e:
            if str(e) != 'runtime digest mismatch':
                raise
        else:
            raise RuntimeError('incorrect review fingerprint accepted')
        print(f'Offline rehearsal: {len(FILES)} artifacts, 12 image mutations and wrong pin rejected')
        print('template SHA-256:', sha256(image).hexdigest())
        print('checker SHA-256:', sha256((root / CHECKER).read_bytes()).hexdigest())
        print('No guest executed, no approval pin or release published.')


if __name__ == '__main__':
    rehearsal()
