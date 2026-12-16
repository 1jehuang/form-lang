#!/usr/bin/env python3
"""External cold-source regression only. Never execute the rebuilt images."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import form_registers

BOOT = Path(__file__).resolve().parents[1] / 'bootstrap'
ZERO = BOOT / 'zero'


def exact(path, rebuilt):
    stored = path.read_bytes()
    if stored != rebuilt:
        offset = next((i for i, (a, b) in enumerate(zip(stored, rebuilt)) if a != b),
                      min(len(stored), len(rebuilt)))
        raise SystemExit(f'{path.name}: differs from reconstruction at file byte {offset}')


def check_seed():
    # Same normalization as test-registers-native.py, without its guest dependencies.
    text = (BOOT / 'registers.form').read_bytes()
    lines = [line for raw in text.splitlines() if (line := raw.partition(b'#')[0].strip())]
    seed = form_registers.lower(lines)
    if not seed.startswith(b'A 1831\n') or seed.count(b'\n') != 1831:
        raise SystemExit('registers.form: expected 1831 scalar rows')
    exact(BOOT / 'registers-seed.form', seed)


def check_hex(image, width):
    # Compare every byte and the checked-in framing, including the last newline.
    data = image.read_bytes()
    rows = (data[i:i + width].hex() + '\n' for i in range(0, len(data), width))
    exact(ZERO / (image.name + '.hex'), ''.join(rows).encode('ascii'))
    return len(data)


def check_monitors(tmp):
    env = dict(os.environ, LC_ALL='C', TMPDIR=str(tmp))
    obj = tmp / 'm.o'
    monitor = tmp / 'monitor'
    virt = tmp / 'virt'
    subprocess.run(['as', '--64', ZERO / 'monitor.S', '-o', obj], env=env, check=True)
    relocs = subprocess.check_output(['readelf', '-r', obj], env=env)
    if relocs.strip() != b'There are no relocations in this file.':
        raise SystemExit('monitor.S: expected no relocations before extracting .text')
    subprocess.run(['objcopy', '-O', 'binary', '-j', '.text', obj, monitor], env=env, check=True)
    linux_size = check_hex(monitor, 16)
    subprocess.run(['clang', '--target=riscv64', '-march=rv64i', '-mabi=lp64', '-nostdlib',
                    '-fuse-ld=lld', '-Wl,-Ttext=0x80000000,--oformat=binary',
                    ZERO / 'virt.S', '-o', virt], env=env, check=True)
    return linux_size, check_hex(virt, 30)


if __name__ == '__main__':
    check_seed()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        linux, bare = check_monitors(Path(directory))
    print(f'PASS: 1831 scalar rows, relocation-free Linux ({linux} bytes), RV64 ({bare} bytes)')
