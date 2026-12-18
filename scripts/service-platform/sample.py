"""Measure only the two trusted user-mode bodies, never execute the template."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile


TEMPLATE = '583088f231ac1b479f028ffdd746107b2d4659f4fc031f17b7311d5be1ae2ccc'
# X64GuestRetAccess and BootExitToReset: file offsets, not virtual addresses.
BODIES = {'form_invoke': (0x19050, 370), 'form_reset': (0x1cb0, 100)}


def reference(image):
    if hashlib.sha256(image).hexdigest() != TEMPLATE:
        raise SystemExit('not the reviewed unpatched SERVICE template')
    return ''.join(
        f'static const unsigned char expected_{name}[] = {{'
        + ','.join(map(str, image[offset:offset + size])) + '};\n'
        for name, (offset, size) in BODIES.items())


def main():
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 -B scripts/service-platform/sample.py')
    header = reference(Path('.lake/serverless/paired.elf').read_bytes())
    with tempfile.TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        exe = tmp / 'sample'
        (tmp / 'reference.h').write_text(header)
        subprocess.run([sys.executable, '-B', 'scripts/kernel/objects.py', tmp, 'Reset', 'Invoke'],
                       stdout=sys.stderr, check=True)
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-Wl,-z,noexecstack', '-I', tmp, Path(__file__).with_suffix('.c'),
                        tmp / 'invoke.o', tmp / 'reset.o', '-o', exe],
                       stdout=sys.stderr, check=True)
        # Check exact symbol extents too, not just the prefixes compared in memory.
        symbols = subprocess.check_output(['nm', '-S', '--defined-only', exe], text=True)
        for name, (_, size) in BODIES.items():
            matches = [line.split() for line in symbols.splitlines() if line.endswith(' ' + name)]
            if len(matches) != 1 or matches[0][-2] != 'T' or int(matches[0][1], 16) != size:
                raise SystemExit(f'unexpected linked symbol: {name}')
        result = subprocess.check_output([exe])
    sys.stdout.buffer.write(result)


if __name__ == '__main__':
    main()
