"""Observe a private Q35 VGA surface. No display window, monitor socket or host inputs."""
import json
import os
import secrets
import select
import subprocess
import tempfile
import time

if __package__:
    from . import console_byte, console_edit, console_line, console_nano, rgb_card, text_screen
else:
    import console_byte
    import console_edit
    import console_nano
    import console_line
    import rgb_card
    import text_screen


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


def _profile(address):
    if type(address) is not int or address not in (0x80000000, 0xc0000000):
        raise ValueError('invalid framebuffer profile')


def _aperture(buses, expected_bar=0x80000000):
    # Corroborate the firmware handoff with the emulator's PCI model.
    _profile(expected_bar)

    def array(value):
        if type(value) is not list:
            raise ValueError('invalid PCI array')
        return value

    def number(record, field):
        value = record[field]
        if type(value) is not int:
            raise ValueError(f'invalid PCI {field}')
        return value

    try:
        devices = [dev for bus in array(buses) for dev in array(bus['devices'])
                   if number(dev['class_info'], 'class') == 0x300]
        if len(devices) != 1:
            raise ValueError('expected one VGA device')
        device = devices[0]
        identity = device['id']
        bars = [bar for bar in array(device['regions']) if number(bar, 'bar') == 0]
        if (number(identity, 'vendor') != 0x1234 or number(identity, 'device') != 0x1111
                or len(bars) != 1 or bars[0]['type'] != 'memory'
                or number(bars[0], 'size') != 16 << 20):
            raise ValueError('unexpected guest framebuffer aperture')
        address = number(bars[0], 'address')
        if address != expected_bar:
            raise ValueError('unexpected guest framebuffer aperture')
        return address
    except (KeyError, TypeError) as exc:
        raise ValueError('malformed PCI reply') from exc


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


def _edit(monitor, keys, *, after_pair=None):
    # A make/break pair can expand to several PS/2 bytes. Do not queue
    # the entire edit into the virtual controller's small FIFO at once.
    events = keys.events()
    for at in range(0, len(events), 2):
        if at:
            time.sleep(min(monitor.remaining(), 0.05))
        if monitor.command('input-send-event', events=events[at:at + 2]) != {}:
            raise ValueError('unexpected edit injection reply')
        if after_pair is not None:
            after_pair(at // 2 + 1)
    return keys.answer


def _trigger(monitor, path, keys):
    # Merely schedules sampling. The caller still requires every guest result,
    # the correct boot path, and (for Form) the complete debug-exit frame.
    seen = bytearray()
    sent = 0
    interactive = type(keys) in (console_line.Prompt, console_byte.Prompt, console_edit.Prompt, console_nano.Prompt)
    pending = type(keys) is console_byte.Prompt
    marker = console_line.ARMED if interactive else _READY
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
            if pending and marker in seen:
                raise ValueError('line prompt before byte injection')
            if pending and console_byte.READY in seen:
                if monitor.command('input-send-event', events=keys.initial()) != {}:
                    raise ValueError('unexpected byte injection reply')
                pending = False
            armed = marker in seen
            if armed and type(keys) in (console_edit.Prompt, console_nano.Prompt):
                # Wait for the terminating byte too. Form prefixes the line
                # with a binary frame; validate decoded channels after exit.
                armed = marker + b'\n' in seen or marker + b'\r\n' in seen
                if path.name != 'wire':
                    armed = armed and marker in seen.replace(b'\r\n', b'\n').split(b'\n')[:-1]
            if not sent and armed:
                if type(keys) is console_byte.Prompt and path.name == 'wire':
                    # Check exactly the first prompt before sending any visible keys.
                    proof = path.with_name('prompt.ppm')
                    if proof.exists() or proof.is_symlink():
                        raise ValueError('stale prompt capture')
                    monitor.command('screendump', filename=proof.name)
                    with proof.open('rb') as capture:
                        text_screen.prompt(capture.read(3 * 4096 * 2160 + 64))
                if type(keys) in (console_edit.Prompt, console_nano.Prompt):
                    sent = _edit(monitor, keys)
                elif interactive:
                    if monitor.command('input-send-event', events=keys.events()) != {}:
                        raise ValueError('unexpected terminal injection reply')
                    sent = keys.answer
                else:
                    sent = _send(monitor, keys)
        if monitor.process.poll() is not None:
            raise RuntimeError(f'guest exited before display measurement: {bytes(seen[-384:])!r}')
        time.sleep(min(monitor.remaining(), 0.02))


def run(directory, command, timeout, *, linux, keys, expected_bar=0x80000000):
    """VGA and QMP over stdio only. The caller supplies its normal private VM."""
    _profile(expected_bar)
    end = time.monotonic() + timeout
    frame = directory / 'card.ppm'
    interactive = type(keys) in (console_line.Prompt, console_byte.Prompt, console_edit.Prompt, console_nano.Prompt)
    challenge = keys.answer if interactive else packed(keys)
    if frame.exists() or frame.is_symlink():
        raise ValueError('stale scanout path')
    # Two fixed Q35 profiles, not a caller-provided VM size. With 2560 MiB
    # OVMF assigns the aperture beyond the supervisor's 3 GiB direct map.
    # Keep this choice identical on Linux and Form; corroborate via QMP.
    cmd = list(command)
    if cmd.count('-m') != 1 or cmd[cmd.index('-m')+1:][:1] not in (['1536'], ['1536M']):
        raise ValueError('invalid baseline VM memory')
    if expected_bar == 0xc0000000:
        cmd[cmd.index('-m') + 1] = '2560M'
    cmd.extend(('-device', 'VGA,vgamem_mb=16', '-qmp', 'stdio'))
    with tempfile.TemporaryFile(dir=directory) as errors, subprocess.Popen(
            cmd, cwd=directory, env={'LC_ALL': 'C', 'TMPDIR': str(directory)},
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=errors, bufsize=0) as child:
        try:
            monitor = _Monitor(child, end)
            sent = _trigger(monitor, directory / ('serial' if linux else 'wire'), keys)
            bar = _aperture(monitor.command('query-pci'), expected_bar)
            monitor.command('screendump', filename=frame.name)
            # Bound file reads even on malformed headers. The raster must
            # be present at the specified origin, not merely somewhere in RAM.
            with frame.open('rb') as stream:
                raw = stream.read(3 * 4096 * 2160 + 64)
            if sent != challenge:
                raise ValueError('missing keyboard challenge')
            if not interactive:
                screen = rgb_card.check(raw)
            elif linux:
                # The Linux font, origin and console history need not match.
                width, height = text_screen.geometry(raw)
                screen = dict(width=width, height=height)
            else:
                screen = text_screen.check(raw, challenge)
            screen['bar'] = bar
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
