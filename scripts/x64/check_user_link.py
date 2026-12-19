"""Extract read-only PT_LOAD bytes from three trusted host test executables.

No executable is run here. GNU nm locates the symbols. The Lean checker
independently validates the actual code, relative targets and read tag.
"""
from pathlib import Path
import struct
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]


def extract(exe):
    data = exe.read_bytes()
    if len(data) < 64 or data[:7] != b'\x7fELF\x02\x01\x01':
        raise ValueError(f'{exe}: expected little-endian ELF64')
    kind, machine, version = struct.unpack_from('<HHI', data, 16)
    if kind not in (2, 3) or machine != 62 or version != 1:
        raise ValueError(f'{exe}: expected linked x86-64 executable')
    offset, = struct.unpack_from('<Q', data, 32)
    size, count = struct.unpack_from('<HH', data, 54)
    if size != 56 or offset + count * size > len(data):
        raise ValueError(f'{exe}: invalid program headers')
    headers = [struct.unpack_from('<II6Q', data, offset + size*i) for i in range(count)]
    symbols = subprocess.check_output(['nm', '--defined-only', '-S', exe], text=True)

    def symbol(name, kind):
        row, = [line.split() for line in symbols.splitlines() if line.split()[-1:] == [name]]
        if row[-2] != kind:
            raise ValueError(f'{exe}: unexpected symbol type for {name}')
        return int(row[0], 16), int(row[1], 16) if len(row) == 4 else None

    def read(addr, length, permissions):
        # Reject holes, BSS, writable bytes and competing mappings, including
        # a segment covering only part of the requested range.
        end = addr + length
        mappings = [h for h in headers if h[0] == 1 and h[3] < end and addr < h[3] + h[6]]
        if len(mappings) != 1:
            raise ValueError(f'{exe}: expected one mapping at {addr:#x}')
        _, flags, start, base, _, filesz, memsz, _ = mappings[0]
        if (flags != permissions or filesz > memsz or base > addr or end > base + filesz
                or start + filesz > len(data) or base + memsz > 2**64):
            raise ValueError(f'{exe}: invalid segment at {addr:#x}')
        return list(data[start + addr - base:start + end - base])

    addr, length = symbol('form_copy_from_user', 'T')
    table, _ = symbol('__start___ex_table', 'R')
    stop, _ = symbol('__stop___ex_table', 'R')
    if length != 55 or stop - table not in (0, 12):
        raise ValueError(f'{exe}: unexpected copy or fixup span')
    return [addr, table, *read(addr, length, 5), *(read(table, 12, 4) if table != stop else [])]


if __name__ == '__main__':
    directory = Path(sys.argv[1]).resolve(strict=True)
    args = []
    for suffix in ['', '_notable', '_land']:
        args.append(' '.join(map(str, extract(directory / ('harness_uc' + suffix)))))
    subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/x64/UserLink.lean', *args],
                   cwd=ROOT, check=True)
