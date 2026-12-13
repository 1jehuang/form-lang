#!/usr/bin/env python3
"""Execute the Sys native translator as RV64, then extract checked output.
This is an emulator/adapter regression, not a proof of QEMU, the loader or ELF.
"""
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time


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
    qemu = os.environ.get('QEMU') or shutil.which('qemu-system-riscv64') or str(Path.home()/'.local/qemu-rv/usr/bin/qemu-system-riscv64')
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR'), prefix='rvnative.') as tmp:
        tmp = Path(tmp)
        sock, serial = tmp/'q', tmp/'serial'
        header = tmp/'count'
        header.write_bytes(struct.pack('<Q', records))
        loaders = ['-device',f'loader,file={header},addr={count_addr},force-raw=on']
        if records:
            snapshot = tmp/'input'
            snapshot.write_bytes(data)
            loaders += ['-device',f'loader,file={snapshot},addr={src},force-raw=on']
        p = subprocess.Popen([qemu, '-M','virt','-m','256M','-bios','none','-display','none',
            '-serial',f'file:{serial}','-no-shutdown','-qmp',f'unix:{sock},server=on,wait=off',
            '-kernel',str(image),*loaders],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        connection = socket.socket(socket.AF_UNIX)
        connection.settimeout(20)
        try:
            deadline = time.monotonic()+20
            while not sock.exists():
                if p.poll() is not None:
                    raise RuntimeError(p.stderr.read().decode())
                if time.monotonic() > deadline:
                    raise RuntimeError('native translator monitor did not start')
                time.sleep(.02)
            connection.connect(str(sock))
            stream = connection.makefile('rwb', buffering=0)
            def message():
                line = stream.readline()
                if not line:
                    raise RuntimeError('QMP closed before native output extraction')
                return json.loads(line)
            if 'QMP' not in message():
                raise RuntimeError('invalid QMP greeting')
            sequence = 0
            def command(name, arguments=None):
                nonlocal sequence
                sequence += 1
                request = {'execute':name,'id':sequence}
                if arguments is not None:
                    request['arguments'] = arguments
                stream.write((json.dumps(request)+'\n').encode())
                while True:
                    response = message()
                    if response.get('id') == sequence:
                        if 'error' in response:
                            raise RuntimeError(response['error'])
                        return response['return']
            command('qmp_capabilities')
            while not serial.exists() or b'[rv64] instret=' not in serial.read_bytes():
                if time.monotonic() > deadline or p.poll() is not None:
                    raise RuntimeError('native translator did not complete: '+(serial.read_text() if serial.exists() else ''))
                command('query-status')
                time.sleep(.02)
            if b'FAULT' in serial.read_bytes():
                raise RuntimeError('native translator faulted')
            command('stop')
            def dump(address, count, name):
                f = tmp/name
                result = command('human-monitor-command', {'command-line':f'pmemsave {address} {count} "{f}"'})
                if result or not f.exists() or f.stat().st_size != count:
                    raise RuntimeError('memory extraction failed: '+str(result))
                return f.read_bytes()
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
        finally:
            connection.close()
            p.terminate()
            try:
                p.wait(timeout=3)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()


if __name__ == '__main__':
    if len(sys.argv) not in (4,5) or (len(sys.argv)==5 and sys.argv[4] != '--reject'):
        raise SystemExit('usage: run-native-translator.py TRANSLATOR.elf SOURCE.form OUTPUT.rv32 [--reject]')
    run(*sys.argv[1:4], rejected=len(sys.argv)==5)
