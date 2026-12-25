"""Observe a private Q35 VGA surface. No display window, monitor socket or host inputs."""
import json
import os
import select
import subprocess
import tempfile
import time

if __package__:
    from . import rgb_card
else:
    import rgb_card


class _Monitor:
    """One QMP command at a time, bounded by the original guest deadline."""
    def __init__(self, process, end):
        self.process = process
        self.end = end
        self.pending = bytearray()
        if 'QMP' not in self.receive():
            raise ValueError('missing QMP greeting')
        self.command('qmp_capabilities')

    def remaining(self):
        left = self.end - time.monotonic()
        if left <= 0:
            raise RuntimeError('scanout timeout')
        return left

    def receive(self):
        stream = self.process.stdout
        while b'\n' not in self.pending:
            if not select.select([stream], [], [], self.remaining())[0]:
                raise RuntimeError('QMP timeout')
            chunk = os.read(stream.fileno(), 65536)
            if not chunk or len(self.pending) + len(chunk) > 1 << 20:
                raise ValueError('truncated or oversized QMP reply')
            self.pending.extend(chunk)
        line, _, self.pending = self.pending.partition(b'\n')
        msg = json.loads(line)
        if not isinstance(msg, dict):
            raise ValueError('invalid QMP reply')
        return msg

    def command(self, name, **args):
        data = json.dumps(dict(execute=name, arguments=args, id=name)).encode() + b'\n'
        if self.process.stdin.write(data) != len(data):
            raise RuntimeError('short QMP write')
        for _ in range(64):
            msg = self.receive()
            if 'event' in msg and 'id' not in msg:
                continue
            if msg.get('id') != name or 'error' in msg or 'return' not in msg:
                raise ValueError(f'invalid QMP response to {name}')
            return msg['return']
        raise ValueError('excess QMP events')


def _aperture(buses):
    # Corroborate the firmware handoff with the emulator's PCI model.
    devices = [dev for bus in buses for dev in bus['devices']
               if dev['class_info']['class'] == 0x300]
    if len(devices) != 1:
        raise ValueError('expected one VGA device')
    device = devices[0]
    identity = device['id']
    bars = [bar for bar in device['regions'] if bar['bar'] == 0]
    if (identity['vendor'] != 0x1234 or identity['device'] != 0x1111 or len(bars) != 1
            or bars[0]['type'] != 'memory' or bars[0]['address'] != 0x80000000
            or bars[0]['size'] != 16 << 20):
        raise ValueError('unexpected guest framebuffer aperture')


def _trigger(monitor, path):
    # Merely schedules sampling. The caller still requires every guest result,
    # the correct boot path, and (for Form) the complete debug-exit frame.
    seen = bytearray()
    while True:
        if path.exists():
            with path.open('rb') as stream:
                stream.seek(len(seen))
                seen.extend(stream.read((4 << 20) + 1 - len(seen)))
            if len(seen) > 4 << 20:
                raise ValueError('display guest output limit exceeded')
            if path.name == 'wire':
                if b'FORM CONTROL DONE' in seen:
                    return
            elif b'FORM CONTROL DONE\r\n' in seen or b'FORM CONTROL DONE\n' in seen:
                return
        if monitor.process.poll() is not None:
            raise RuntimeError(f'guest exited before display measurement: {bytes(seen[-384:])!r}')
        time.sleep(min(monitor.remaining(), 0.02))


def run(directory, command, timeout, *, linux):
    """VGA and QMP over stdio only. The caller supplies its normal private VM."""
    end = time.monotonic() + timeout
    frame = directory / 'card.ppm'
    if frame.exists() or frame.is_symlink():
        raise ValueError('stale scanout path')
    cmd = [*command, '-device', 'VGA,vgamem_mb=16', '-qmp', 'stdio']
    with tempfile.TemporaryFile(dir=directory) as errors, subprocess.Popen(
            cmd, cwd=directory, env={'LC_ALL': 'C', 'TMPDIR': str(directory)},
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors, bufsize=0) as child:
        try:
            monitor = _Monitor(child, end)
            _trigger(monitor, directory / ('serial' if linux else 'wire'))
            _aperture(monitor.command('query-pci'))
            monitor.command('screendump', filename=frame.name)
            # Bound file reads even on malformed headers. The raster must
            # be present at the specified origin, not merely somewhere in RAM.
            with frame.open('rb') as stream:
                screen = rgb_card.check(stream.read(3 * 4096 * 2160 + 64))
            if linux:
                monitor.command('quit')
            code = child.wait(timeout=monitor.remaining())
            errors.seek(0)
            diagnostic = errors.read(512)
            if diagnostic or (linux and code != 0):
                raise RuntimeError(f'display QEMU exit {code}: {diagnostic!r}')
            return code, screen
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()
