"""Run a bare-metal RV64 image to the monitor and read exact RAM spans."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import time


@contextmanager
def halted(image, tmp, loaders, *, expected_input=None, expected_spans=()):
    qemu = os.environ.get('QEMU') or shutil.which('qemu-system-riscv64') or str(Path.home()/'.local/qemu-rv/usr/bin/qemu-system-riscv64')
    sock, serial = tmp/'q', tmp/'serial'
    # Negotiate the monitor before any fast guest can reach shutdown.
    p = subprocess.Popen([qemu, '-S', '-M','virt','-m','256M','-bios','none','-display','none',
        '-serial',f'file:{serial}','-no-shutdown','-qmp',f'unix:{sock},server=on,wait=off',
        '-kernel',str(image),*loaders],
        stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    connection = None
    stream = None
    try:
        deadline = time.monotonic()+60
        while True:
            if p.poll() is not None:
                raise RuntimeError(p.stderr.read().decode())
            if time.monotonic() > deadline:
                raise RuntimeError('RV64 guest monitor did not start')
            # bind creates the path before QEMU calls listen. A busy host
            # can schedule us in that gap. Only retry before the handshake.
            connection = socket.socket(socket.AF_UNIX)
            connection.settimeout(20)
            try:
                connection.connect(str(sock))
                break
            except (FileNotFoundError, ConnectionRefusedError):
                connection.close()
                time.sleep(.02)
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
        def dump(address, count, name):
            f = tmp/name
            result = command('pmemsave', {'val': address, 'size': count, 'filename': str(f)})
            if result or not f.exists() or f.stat().st_size != count:
                raise RuntimeError('memory extraction failed: '+str(result))
            data = f.read_bytes()
            if len(data) != count:
                raise RuntimeError('memory extraction length changed')
            return data
        command('qmp_capabilities')
        if expected_input is not None:
            expected_spans = (*expected_spans, expected_input)
        for i, (base, framed) in enumerate(expected_spans):
            if dump(base, len(framed), f'input-readback{i}') != framed:
                raise RuntimeError('RV64 input readback mismatch')
        command('cont')
        # A UART prefix can appear before the counter or shutdown store.
        # With -no-shutdown the guest itself must reach a stopped snapshot.
        while True:
            status = command('query-status')
            if status.get('status') == 'shutdown' and status.get('running') is False:
                break
            if status.get('running') is not True:
                raise RuntimeError('unexpected RV64 guest state: '+str(status))
            if time.monotonic() > deadline or p.poll() is not None:
                raise RuntimeError('RV64 guest did not shut down')
            time.sleep(.02)
        report = serial.read_bytes()
        if b'FAULT' in report:
            raise RuntimeError('RV64 guest faulted')
        counter = re.search(rb'\n\[rv64\] instret=(0|[1-9][0-9]{0,19})\n\Z', report)
        if not counter or int(counter[1]) >= 2**64:
            raise RuntimeError('invalid RV64 completion report')
        yield dump
    finally:
        if stream is not None:
            stream.close()
        if connection is not None:
            connection.close()
        p.terminate()
        try:
            p.wait(timeout=3)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
        finally:
            p.stderr.close()
