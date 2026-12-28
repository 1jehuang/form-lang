"""Real EFI-boot tests (arch_console.py) and offline unit tests (unittest)."""
from contextlib import contextmanager
from hashlib import sha256
import os
from pathlib import Path
import re
import secrets
import struct
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

if __package__:
    from . import arch_console as console, arch_window, test_fb_foot as wayland, text_screen
else:
    import arch_console as console
    import arch_window
    import test_fb_foot as wayland
    import text_screen


require = console.efi.require
_LINE = console.PROMPT
_START = (console.BANNER, console.HELP)
_END = 'Session ended. RAM files discarded on reset.'


def _key(m, *keys):
    m.cmd('send-key', keys=[dict(type='qcode', data=k) for k in keys], **{'hold-time': 30})
    time.sleep(.065)


def _screen(m, *lines):
    def match(image):
        try:
            text_screen._check(image, lines)
        except ValueError:
            return False
        return True
    image = wayland._wait(m, match, 'unexpected VT contents after ' + lines[-1].strip())
    require(arch_window.viewport(image)[:2] == (640, 400), 'stale firmware outside text area')
    return text_screen._check(image, lines)


def _shell(m):
    lines = list(_START)

    def command(line, *output):
        wayland._line(m, line)
        lines.extend((_LINE + line, *output))
        return _screen(m, *lines, _LINE)

    command('form --check /demo.form', 'checked doubled by affine')
    command('form --kind form /demo.form binary', 'checked doubled by affine',
            '/demo.form -> binary (32 form bytes)')
    compiler = command('wc -c binary', '32 binary')
    command('git init -q')
    command('cp /demo.form demo.form')
    command('git add demo.form')
    command('git commit -qm first')
    command('git branch --show-current', 'main')
    command('git log -1 --format=%an:%ae', 'Form Offline:offline@localhost')
    command('git ls-remote .', "fatal: transport 'file' not allowed")
    command('git show HEAD:demo.form >saved.form')
    history = command('form --check saved.form', 'checked doubled by affine')

    def editor(row, prefix):
        wayland._wait(m, lambda image: text_screen.prefix(image, row, prefix), 'missing ' + prefix)

    # The challenge does not exist anywhere in the image. Force a cursor
    # movement and deletion, then read the file from a separate process.
    answer = secrets.token_hex(6)
    wayland._line(m, 'nano note')
    editor(0, '  GNU nano ')
    typo = answer[:-1] + 'z' + answer[-1]
    for code in typo:
        _key(m, code)
    editor(1, typo)
    _key(m, 'left')
    _key(m, 'backspace')
    editor(1, answer + ' ')
    _key(m, 'ctrl', 'x')
    editor(22, 'Save modified buffer?')
    _key(m, 'y')
    editor(22, 'Write to File: note')
    _key(m, 'ret')
    # Nano intentionally leaves the last buffer above the shell prompt.
    # Only after the subsequent scroll can the full readback be checked.
    editor(24, _LINE)
    wayland._line(m, 'cat note')
    saved = _screen(m, *([''] * 22), _LINE + 'cat note', answer, _LINE)
    wayland._line(m, 'exit')
    ended = _screen(m, _END)
    return dict(compiled=compiler, git_readback=history, nano_readback=saved, exit=ended)


def _session(work, image, callback, *, iommu):
    with console.guest(work, image, accelerated=True, iommu=iommu) as m:
        m.wait(console.WARNING)
        before = console.native_boot.block_stats(m, ('probe',), 'none')
        _key(m, 'r')
        _key(m, 'ret')
        _screen(m, *_START, _LINE)
        tape = m.tape()
        require(tape.count(console.WARNING) == 1 and b'failed to start' not in tape,
                'unexpected firmware retry')
        report = callback(m)
        require(m.tape() == tape, 'serial output after admission')
        require(console.native_boot.block_stats(m, ('probe',), 'none') == before,
                'block access after confirmation')
        return report


_FAILURE = re.compile(rb'BdsDxe: failed to start (Boot[0-9a-fA-F]{4} "UEFI Non-Block Boot Device" '
                      rb'from [^\r\n]+): (Aborted|Unsupported)\r\n')


def _refusal(work, image, keys=(), *, keyboard=True, unsupported=False):
    with console.guest(work, image, accelerated=True, keyboard=keyboard) as m:
        if keys:
            m.wait(console.WARNING)
            for code in keys:
                _key(m, code)
        end = time.monotonic() + 18
        while time.monotonic() < end:
            tape = m.tape()
            match = _FAILURE.search(tape)
            if match:
                break
            time.sleep(.04)
        else:
            raise ValueError('missing firmware rejection: ' + work.name)
        # Firmware can start another fallback attempt. Require the failure of
        # this very boot, not a timeout, hang, menu, or unrelated device.
        first = tape[:match.start()]
        require(first.count(b'BdsDxe: starting ' + match[1] + b'\r\n') == 1 and
                first.count(console.WARNING) == int(bool(keys)) and
                match[2] == (b'Unsupported' if unsupported else b'Aborted') and
                not any(x in first for x in (b'ASSERT', b'Exception', b'failed to start')),
                'different refusal: ' + work.name)


def _damaged(image, fault):
    # Corrupt one *data* field in a privately linked PE. Nothing in the RX
    # section changes. The user cannot submit arbitrary image or media paths.
    p = console.efi.DATA_FILE + 8
    supervisor = p + 16
    receipt = supervisor + console.efi.LOW_BYTES
    archive = receipt + 72
    data = bytearray(image)
    n, size = struct.unpack_from('<QQ', data, p)
    require(size == archive + n - p and archive + n <= len(data), 'not an embedded image')
    if fault == 'external':
        struct.pack_into('<Q', data, p+8, archive-p)
    elif fault == 'length':
        struct.pack_into('<Q', data, p+8, size-1)
    elif fault == 'archive':
        data[archive+n-1] ^= 1
    elif fault == 'supervisor':
        data[receipt-1] ^= 1
    elif fault == 'silent':
        data[supervisor+0x5b2] ^= 1
        data[receipt+40:archive] = sha256(data[supervisor:receipt]).digest()
    elif fault == 'format':
        data[archive] ^= 1
        data[receipt:receipt+32] = sha256(data[archive:archive+n]).digest()
    else:
        raise ValueError('unknown image fault')
    return bytes(data)


def exercise(work, image):
    """A status or text log alone cannot attest to a working shell or compositor."""
    shell = _session(work / 'shell', image, _shell, iommu=True)
    desk = _session(work / 'desk', image, wayland.exercise, iommu=False)
    controls = {'cancel': ('esc',), 'second': ('r', 'esc'), 'enter': ('ret',),
                'no-8042': ('r', 'ret')}
    for name, keys in controls.items():
        usb = name == 'no-8042'
        _refusal(work / name, image, keys, keyboard=not usb, unsupported=usb)
    faults = ('external', 'length', 'archive', 'supervisor', 'silent', 'format')
    for name in faults:
        _refusal(work / name, _damaged(image, name), unsupported=name in ('external', 'length'))
    return dict(guest='KVM/OVMF, not physical hardware', image_sha256=sha256(image).hexdigest(),
                shell=shell, wayland=desk, block_operations_after_consent=0,
                refused=[*controls, *faults])


class Console(unittest.TestCase):
    def test_bundle(self):
        kernel = bytes(console.efi.LOW_BYTES)
        archive = console.linux_control.newc({'/init': b'fixture'})
        actual = console.bundle(kernel, archive)
        self.assertEqual(actual, struct.pack('<QQ', len(archive), len(actual)) + kernel +
                         sha256(archive).digest() + bytes(8) + sha256(kernel).digest() + archive)
        for wrong in (b'', b'070701', b'x'*200, bytearray(archive)):
            with self.assertRaises(ValueError):
                console.bundle(kernel, wrong)
        for wrong in (b'', kernel[:-1], kernel + b'x', bytearray(kernel)):
            with self.assertRaises(ValueError):
                console.bundle(wrong, archive)

    def test_isolation(self):
        args = console.qemu(accelerated=True)
        self.assertEqual(args.count('-drive'), 1)
        for flag, value in (('-qmp', 'stdio'), ('-nic', 'none'), ('-display', 'none'),
                            ('-drive', 'file=probe.fat,format=raw,if=none,id=probe,readonly=on')):
            self.assertEqual(args[args.index(flag)+1], value)
        for arg in args:
            self.assertNotRegex(arg, r'/dev/|vfio|^-net|^-fsdev|^-virtfs|^-blockdev')
        for arg in ('accelerated', 'keyboard', 'iommu'):
            with self.assertRaises(ValueError):
                console.qemu(**{arg: 'yes'})

    def test_focus(self):
        m = Mock()
        keys = arch_window.Keys(m)
        for code in (8, 999, 8+29, 8+45):
            keys.send(code, True)
        keys.release()
        keys.release()
        events = [call.kwargs['events'][0]['data'] for call in m.cmd.call_args_list]
        self.assertEqual([(event['key']['data'], event['down']) for event in events],
                         [('ctrl', True), ('x', True), ('x', False), ('ctrl', False)])

    def test_restart(self):
        image = b'private test image'
        ended = []

        @contextmanager
        def run(directory, pe, *, accelerated, paused):
            self.assertIs(pe, image)
            self.assertTrue(accelerated and paused)
            self.assertFalse(any(path.exists() for path in ended))
            directory.mkdir()
            (directory / 'probe.fat').write_bytes(pe)
            yield directory
            ended.append(directory)

        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp, \
                patch.object(console, 'guest', run):
            show = Mock(side_effect=[True, False])
            console.interactive(Path(tmp), image, show)
            self.assertEqual([c.args[0] for c in show.call_args_list], ended)
            self.assertEqual(len(ended), 2)
            self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_viewport(self):
        body = b'P6\n800 600\n255\n' + bytes(3*800*600)
        self.assertEqual(arch_window.viewport(body), (640, 400, bytes(640*400*3)))
        for x, y in ((1, 47), (640, 250), (100, 448)):
            frame = bytearray(body)
            frame[3*((y-600)*800+x)] = 1
            self.assertEqual(arch_window.viewport(bytes(frame))[:2], (800, 600))
        with self.assertRaises(ValueError):
            arch_window.viewport(body[:-1])


if __name__ == '__main__':
    unittest.main()
