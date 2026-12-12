"""Run the public checker on independent copies, never modify the supplied image."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = 'Lean rejected page tables or job CR3'
PIN = 'unrecognized ELF envelope'
NX = 1 << 63


def run(path, name, image, reason=None):
    path.write_bytes(image)
    r = subprocess.run([sys.executable, HERE / 'check.py', path],
                       capture_output=True, text=True)
    if reason is None:
        good = r.returncode == 0 and 'PASS:' in r.stdout
    else:
        good = r.returncode == 1 and f'FAIL: {reason}' in r.stderr
    if not good:
        raise RuntimeError(f'{name}: {r.returncode} {r.stdout} {r.stderr}')
    print(f'{name}: {reason or "accepted"}')


def main(src):
    original = src.read_bytes()
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        path = Path(d) / 'candidate.elf'
        run(path, 'baseline', original)
        patched = bytearray(original)
        for off in (0x8000, 0x12000):
            patched[off:off+2072] = bytes(range(256))*8 + bytes(24)
        run(path, 'both inputs changed', patched)
        for name, off, word in [
            ('A data aliases B', 0x7008, NX | 0x111007),
            ('B stack aliases A', 0x11020, NX | 0x108007),
            ('A executable peer alias in guard', 0x7018, 0x111005),
            ('B writable shared text', 0x11000, 0x200007),
            ('A executable stack', 0x7020, 0x108007),
            ('A quota metadata exposed', 0x6018, NX | 0x600087),
            ('B quota CUR exposed', 0x10010, NX | 0x400087),
            ('A supervisor huge page user bit', 0x6000, 0x87),
            ('B PDPT huge page', 0xf000, 0x87),
            ('A redirected PML4', 0x4000, 0x10e007),
            ('B extra last PML4 slot', 0xeff8, 0x104007),
            ('B last PTE high bit', 0x11ff8, NX),
            ('A job selects B', 0xa008, 0x10d000),
            ('B job selects A', 0x14008, 0x103000),
        ]:
            mutant = bytearray(original)
            struct.pack_into('<Q', mutant, off, word)
            run(path, name, mutant, LEAN)
        for name, off in [('PT_LOAD paddr', 96), ('boot CR3', 0x1023),
                          ('EFER NXE', 0x1032), ('job data pointer', 0xa018)]:
            mutant = bytearray(original)
            mutant[off] ^= 8
            run(path, name, mutant, PIN)
        run(path, 'truncated', original[:-1], 'wrong paired ELF size')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
