"""Run a bare-metal RV64 image to the monitor and read exact RAM spans."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import time


@contextmanager
def halted(image, tmp, loaders):
    qemu = os.environ.get('QEMU') or shutil.which('qemu-system-riscv64') or str(Path.home()/'.local/qemu-rv/usr/bin/qemu-system-riscv64')
    sock, serial = tmp/'q', tmp/'serial'
    # Negotiate the monitor before any fast guest can reach shutdown.
    p = subprocess.Popen([qemu, '-S', '-M','virt','-m','256M','-bios','none','-display','none',
        '-serial',f'file:{serial}','-no-shutdown','-qmp',f'unix:{sock},server=on,wait=off',
        '-kernel',str(image),*loaders],
        stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    connection = socket.socket(socket.AF_UNIX)
    connection.settimeout(20)
    try:
        deadline = time.monotonic()+60
        while not sock.exists():
            if p.poll() is not None:
                raise RuntimeError(p.stderr.read().decode())
            if time.monotonic() > deadline:
                raise RuntimeError('RV64 guest monitor did not start')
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
        command('cont')
        while not serial.exists() or b'[rv64] instret=' not in serial.read_bytes():
            if time.monotonic() > deadline or p.poll() is not None:
                raise RuntimeError('RV64 guest did not complete: '+(serial.read_text() if serial.exists() else ''))
            command('query-status')
            time.sleep(.02)
        if b'FAULT' in serial.read_bytes():
            raise RuntimeError('RV64 guest faulted')
        command('stop')
        def dump(address, count, name):
            f = tmp/name
            result = command('pmemsave', {'val': address, 'size': count, 'filename': str(f)})
            if result or not f.exists() or f.stat().st_size != count:
                raise RuntimeError('memory extraction failed: '+str(result))
            return f.read_bytes()
        yield dump
    finally:
        connection.close()
        p.terminate()
        try:
            p.wait(timeout=3)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()

