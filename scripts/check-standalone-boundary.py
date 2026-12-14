#!/usr/bin/env python3
"""Offline drift guard for the single-boot SERVICE image, never a VM runner."""
import argparse
from contextlib import closing
import fcntl
import hashlib
import os
from pathlib import Path
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SERVICE = ROOT / 'scripts/serverless'
BOOT = ROOT / 'scripts/formboot'
sys.path.insert(0, str(SERVICE))
import ingress
import paired


def require(ok, message):
    if not ok:
        raise ValueError(message)


def link(directory):
    # Only the guest link steps of serverless.sh. No shared library or VM test.
    for script, *args in [('serverless/emit', directory), ('formboot/Dispatch', directory/'dispatch.o'),
                          ('kadmission/emit', directory, '0', '1')]:
        subprocess.run(['lake', 'env', 'lean', '--run', f'scripts/{script}.lean', *args],
                       cwd=ROOT, check=True)
    shutil.copy(SERVICE/'lifecycle.inc', directory)
    shutil.copy(SERVICE/'payload.inc', directory/'fixture.inc')
    shutil.copy(directory/'invoke.o', directory/'payload.o')
    subprocess.run(['as', '--64', '--defsym', 'SERVICE=1', '-I', BOOT, '-o', 'boot.o', BOOT/'boot.S'],
                   cwd=directory, check=True)
    quota = sorted(p.name for p in directory.glob('kadmission_*_0_*.o'))
    subprocess.run(['ld', '-m', 'elf_x86_64', '-z', 'max-page-size=4096', '-T', BOOT/'kernel.ld',
                    '-o', 'kernel', 'boot.o', 'dispatch.o', 'reset.o', 'payload.o', *quota],
                   cwd=directory, check=True)
    subprocess.run(['objcopy', '-O', 'elf32-i386', 'kernel', 'paired.elf'], cwd=directory, check=True)
    return directory/'paired.elf'


def inspect(image):
    blob = image.read_bytes()
    require(blob[:7] == b'\x7fELF\x01\x01\x01' and struct.unpack_from('<HH', blob, 16) == (2, 3),
            'expected little-endian ELF32 i386 EXEC')
    entry, phoff = struct.unpack_from('<II', blob, 24)
    size, count = struct.unpack_from('<HH', blob, 42)
    kinds = [struct.unpack_from('<I', blob, phoff + size*i)[0] for i in range(count)]
    require(kinds == [1]*4 + [0x6474e551], 'expected only four LOADs and GNU_STACK, no INTERP/DYNAMIC')
    require(not subprocess.check_output(['nm', '-u', image]), 'undefined symbols')
    require(struct.unpack_from('<III', blob, 0x1000) == (0x1badb002, 0, 0xe4524ffe), 'Multiboot v1')
    require(entry == 0x100010 and blob[0x1010:0x1012] == b'\xfa\xfc', 'expected CLI, CLD at entry')
    require(blob[0x1042:0x1049] == struct.pack('<BIH', 0xea, 0x100049, 8), 'long-mode jump')
    # Reviewed file offsets, not a scan for opcodes in arbitrary data. The
    # console routines are in .data, so objdump -d alone would miss them.
    require(blob[0x1116:0x111b] == bytes.fromhex('e8 f2 02 00 00'), 'boot call to start_service')
    require(blob[0x132e:0x1337] == bytes.fromhex('48 85 c0 0f 84 0d 0d 00 00'), 'zero next -> done')
    require(blob[0x2066:0x206b] == bytes.fromhex('89 d8 e7 f4 f4'), 'debug exit then HLT')
    require(hashlib.sha256(blob).hexdigest() ==
            '583088f231ac1b479f028ffdd746107b2d4659f4fc031f17b7311d5be1ae2ccc',
            'not the reviewed unpatched SERVICE image')
    print('PASS: static Multiboot _start=0x100010, start_service, zero-next exit, OUT 0xf4, HLT')
    return blob


def handoffs(image, blob, directory):
    account = directory/'lane.db'
    anchor = directory/'anchors'
    anchor.mkdir(mode=0o700)
    stages = []
    checked = None
    seals = fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL

    def intercept(argv, timeout, cwd, *, vm=False, image_fd=-1):
        # Never execute argv. Only launch the known offline checker below.
        nonlocal checked
        stages.append('vm' if vm else 'check')
        elf = f'/proc/self/fd/{image_fd}'
        require(fcntl.fcntl(image_fd, fcntl.F_GET_SEALS) & seals == seals, 'unsealed handoff')
        require(Path(elf).read_bytes() == expected, 'unexpected bytes in private image')
        if not vm:
            require(argv == [sys.executable, 'scripts/kpages/check.py', '--service-wire', elf],
                    'missing service admission')
            checked = os.fstat(image_fd)
            with closing(sqlite3.connect(account)) as db:
                row = db.execute('SELECT epoch, fuel FROM lane').fetchone()
            require(row == (str(epoch+1), str(1-epoch)), 'reservation not committed before check')
            prediction = subprocess.check_output([sys.executable, 'scripts/kpages/check.py',
                                                  '--service-wire', elf], cwd=ROOT, pass_fds=(image_fd,))
            return 0, prediction
        require(checked is not None and os.path.samestat(checked, os.fstat(image_fd)),
                'VM did not receive checked memfd')
        require(argv[0] == 'qemu-system-x86_64' and argv[argv.index('-kernel')+1] == elf and
                argv[argv.index('-serial')+1] == 'stdio' and
                'isa-debug-exit,iobase=0xf4,iosize=4' in argv, 'VM handoff changed')
        # Independent synthetic wire fixture, NOT an observed guest result.
        return 33, (f'0000000000201000 0000000000000001 {42+epoch:016x} \n'
                    '0000000000202000 0000000000000001 00000000000000ff \nFORM BOOT DONE\n').encode()

    with patch.dict(os.environ, FORM_ANCHOR_ROOT=str(anchor)), patch.object(ingress, 'IMAGE', image), \
            patch.object(paired, 'bounded', intercept):
        ingress.init(account, 2)
        for epoch in range(2):
            expected = bytearray(blob)
            struct.pack_into('<259Q', expected, 0x8000, 41+epoch, 1, 1, 1, *([0]*255))
            struct.pack_into('<259Q', expected, 0x12000, 0, 1, 1, 2, *([0]*255))
            job = {'epoch': epoch, 'input': 41+epoch, 'program': '01'}
            require(ingress.invoke(account, job) == {'status': 'result', 'value': 42+epoch}, 'receipt')
            require(ingress.invoke(account, job) == {'status': 'rejected'}, 'replay')
            require(stages == ['check', 'vm']*(epoch+1), 'expected a fresh launch per request')
    print('PASS: two host reservations, sealed pairs, real service checks, two mocked VM launches')
    print('Observed boot-only boundary. No guest execution, persistent service or release proof.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('image', nargs='?', type=Path, help='unpatched paired.elf (default: fresh link)')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        directory = Path(tmp).resolve()
        image = args.image or link(directory)
        handoffs(image, inspect(image), directory)
