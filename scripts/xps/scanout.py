"""Observe a private Q35 VGA surface. No display window, monitor socket or host inputs."""
import json
import os
import secrets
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


# Linux UAPI input-event-codes.h. Use QMP qcodes, never data from a terminal,
# a real device or a guest. In particular this cannot inject a control chord.
_LETTERS = dict(zip('qwertyuiopasdfghjklzxcvbnm',
                    (*range(16, 26), *range(30, 39), *range(44, 51)), strict=True))
_ARROWS = dict(up=103, left=105, right=106, down=108)
_CODES = _LETTERS | _ARROWS
_READY = b'ROUTE ready=0000000000000001'


def keyset():
    # Include one extended (E0) key at a non-fixed position. Keep both
    # copies of the guest binary and ramdisk independent of this challenge.
    rand = secrets.SystemRandom()
    keys = rand.sample(list(_LETTERS), 3)
    keys.insert(rand.randrange(4), rand.choice(list(_ARROWS)))
    return tuple(keys)


def packed(keys):
    if (not isinstance(keys, tuple) or len(keys) != 4 or
            any(not isinstance(key, str) or key not in _CODES for key in keys) or
            len(set(keys)) != 4 or sum(k in _ARROWS for k in keys) != 1):
        raise ValueError('invalid keyboard challenge')
    return int.from_bytes(bytes(_CODES[k] for k in keys), 'big')


def _send(monitor, keys):
    code = packed(keys)
    events = [dict(type='key', data=dict(down=down, key=dict(type='qcode', data=k)))
              for k in keys for down in (True, False)]
    if monitor.command('input-send-event', events=events) != {}:
        raise ValueError('unexpected keyboard injection reply')
    return code


def _trigger(monitor, path, keys):
    # Merely schedules sampling. The caller still requires every guest result,
    # the correct boot path, and (for Form) the complete debug-exit frame.
    seen = bytearray()
    sent = 0
    while True:
        if path.exists():
            with path.open('rb') as stream:
                stream.seek(len(seen))
                seen.extend(stream.read((4 << 20) + 1 - len(seen)))
            if len(seen) > 4 << 20:
                raise ValueError('display guest output limit exceeded')
            complete = (b'FORM CONTROL DONE' in seen if path.name == 'wire' else
                        b'FORM CONTROL DONE\r\n' in seen or b'FORM CONTROL DONE\n' in seen)
            if complete:
                return sent
            if not sent and _READY in seen:
                sent = _send(monitor, keys)
        if monitor.process.poll() is not None:
            raise RuntimeError(f'guest exited before display measurement: {bytes(seen[-384:])!r}')
        time.sleep(min(monitor.remaining(), 0.02))


def run(directory, command, timeout, *, linux, keys):
    """VGA and QMP over stdio only. The caller supplies its normal private VM."""
    end = time.monotonic() + timeout
    frame = directory / 'card.ppm'
    packed(keys)
    if frame.exists() or frame.is_symlink():
        raise ValueError('stale scanout path')
    cmd = [*command, '-device', 'VGA,vgamem_mb=16', '-qmp', 'stdio']
    with tempfile.TemporaryFile(dir=directory) as errors, subprocess.Popen(
            cmd, cwd=directory, env={'LC_ALL': 'C', 'TMPDIR': str(directory)},
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors, bufsize=0) as child:
        try:
            monitor = _Monitor(child, end)
            sent = _trigger(monitor, directory / ('serial' if linux else 'wire'), keys)
            _aperture(monitor.command('query-pci'))
            monitor.command('screendump', filename=frame.name)
            # Bound file reads even on malformed headers. The raster must
            # be present at the specified origin, not merely somewhere in RAM.
            with frame.open('rb') as stream:
                screen = rgb_card.check(stream.read(3 * 4096 * 2160 + 64))
            screen['injected'] = sent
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
