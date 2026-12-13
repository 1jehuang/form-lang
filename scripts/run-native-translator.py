#!/usr/bin/env python3
"""Execute the Sys native translator as RV64, then extract checked output.
This is an emulator/adapter regression, not a proof of QEMU, the loader or ELF.
"""
from rv64_guest import halted
import os
from pathlib import Path
import struct
import sys
import tempfile


def run(image, source, output, rejected=False):
    source = Path(source).resolve()
    image = Path(image).resolve()
    output = Path(output).resolve()
    # Count and deliver the same bounded snapshot, even if the source changes.
    with source.open('rb') as handle:
        data = handle.read(2048 * 32 + 1)
    records, partial = divmod(len(data), 32)
    src, dst, end_addr, status_addr, base, count_addr = map(int, image.with_name('translator.layout').read_text().split())
    if (count_addr != src - 8 or dst - src != 2048 * 32 or
            end_addr != dst - 8 or status_addr != dst - 16):
        raise ValueError('invalid runtime-count translator layout')
    if partial or records > 2048:
        raise ValueError('native translator input record framing or count invalid')
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR'), prefix='rvnative.') as tmp:
        tmp = Path(tmp)
        header = tmp/'count'
        header.write_bytes(struct.pack('<Q', records))
        loaders = ['-device',f'loader,file={header},addr={count_addr},force-raw=on']
        if records:
            snapshot = tmp/'input'
            snapshot.write_bytes(data)
            loaders += ['-device',f'loader,file={snapshot},addr={src},force-raw=on']
        with halted(image, tmp, loaders) as dump:
            status = struct.unpack('<Q',dump(status_addr,8,'status'))[0]
            if rejected:
                if status != 1:
                    raise RuntimeError(f'native translator accepted invalid source (status={status})')
                print('PASS native RV64 translator rejected unsupported input, no output published')
                return
            if status:
                raise RuntimeError(f'native translator rejected source (status={status})')
            end = struct.unpack('<Q',dump(end_addr,8,'end'))[0]
            if not base < end <= base + 4*records+1:
                raise RuntimeError('invalid native output end')
            words = [x[0] for x in struct.iter_unpack('<Q',dump(dst,8*(end-base),'words'))]
            if not words or words[-1] != 0x73 or any(x >= 2**32 for x in words):
                raise RuntimeError('invalid native instruction word or missing halting ecall')
            output.write_bytes(b''.join(struct.pack('<I',w) for w in words))
            print(f'PASS native RV64 translator executed and emitted {len(words)} checked native words')


if __name__ == '__main__':
    if len(sys.argv) not in (4,5) or (len(sys.argv)==5 and sys.argv[4] != '--reject'):
        raise SystemExit('usage: run-native-translator.py TRANSLATOR.elf SOURCE.form OUTPUT.rv32 [--reject]')
    run(*sys.argv[1:4], rejected=len(sys.argv)==5)
