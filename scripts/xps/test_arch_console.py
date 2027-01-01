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
    from . import arch_console as console, arch_window, test_fb_foot as wayland, test_niri_fb, text_screen, smp_boot
else:
    import arch_console as console
    import arch_window
    import test_fb_foot as wayland
    import text_screen
    import smp_boot
    import test_niri_fb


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

    command('form --check --kind rows /demo.form', 'checked doubled by affine')
    command('form --kind rows /demo.form binary', 'checked doubled by affine',
            '/demo.form -> binary (32 component ISA bytes)')
    compiler = command('wc -c binary', '32 binary')
    command('git init -q')
    command('cp /demo.form demo.form')
    command('git add demo.form')
    command('git commit -qm first')
    command('git branch --show-current', 'main')
    command('git log -1 --format=%an:%ae', 'Form Offline:offline@localhost')
    command('git ls-remote .', "fatal: transport 'file' not allowed")
    command('git show HEAD:demo.form >saved.form')
    history = command('form --check --kind rows saved.form', 'checked doubled by affine')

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


def _threads(m, cpus):
    # The guest independently collects CPUID bits and checks all 20 jobs.
    # Require a simultaneous BSP/user witness for each AP in a tagged loop
    # under the installed private root, not just a boot cookie or a tick.
    ap = console.ap_threads
    ids = cpus['apic']
    line = ap.command(ids) + ' && echo done'
    wayland._line(m, line)
    samples = ap.observe(m, ids, shadows=cpus['shadows'])
    lines = (*_START, _LINE + line, *ap.expected(ids).splitlines(), 'done')
    screen = _screen(m, *lines, _LINE)
    activity = smp_boot.activity(m, cpus)
    # Exercise the same executable again. Only a complete run with the
    # independently expected, observed mask and exact exit 1 is a refusal.
    wrong, refusal = ap.mismatch(ids)
    wayland._line(m, wrong)
    denied = _screen(m, *lines, _LINE + wrong, refusal, 'status=1', _LINE)
    return dict(screen=screen, samples=samples, activity=activity, refused_mask=denied)


def _session(work, image, callback=None, *, iommu, cores=16, xps=False):
    with console.guest(work, image, accelerated=True, iommu=iommu, cores=cores, xps=xps) as m:
        m.wait(console.WARNING, timeout=60)
        before = console.native_boot.block_stats(m, ('probe',), 'none')
        _key(m, 'r')
        _key(m, 'ret')
        _screen(m, *_START, _LINE)
        tape = m.tape()
        require(tape.count(console.WARNING) == 1 and b'failed to start' not in tape,
                'unexpected firmware retry')
        cpus = smp_boot.observe(m, image, cores, xps=xps)
        m.limit = time.monotonic() + 150
        report = _threads(m, cpus) if callback is None else callback(m)
        report['startup'] = cpus
        require(m.tape() == tape, 'serial output after admission')
        require(console.native_boot.block_stats(m, ('probe',), 'none') == before,
                'block access after confirmation')
        return report


_FAILURE = re.compile(rb'BdsDxe: failed to start (Boot[0-9a-fA-F]{4} "UEFI Non-Block Boot Device" '
                      rb'from [^\r\n]+): (Aborted|Unsupported)\r\n')


def _refusal(work, image, keys=(), *, keyboard=True, unsupported=False, cores=1,
             xps=False, trial=None):
    with console.guest(work, image, accelerated=True, keyboard=keyboard, cores=cores, xps=xps) as m:
        if trial is not None:
            m.wait(b'T: test and return.', timeout=60)
            before = console.native_boot.block_stats(m, ('probe',), 'none')
            if trial:
                _key(m, 't')
            else:
                _key(m, 'shift', 't')
            label = b'Form check: ' + (b'PASS' if trial else b'FAIL') + b'. Key to return.'
            m.wait(label)
            require(m.tape().count(b'Form check: ') == 1 and
                    console.native_boot.block_stats(m, ('probe',), 'none') == before,
                    'unexpected preflight or block access')
            # A dismissal key, even Enter or R, can never leave boot services.
            _key(m, *keys)
        elif keys:
            m.wait(console.WARNING, timeout=60)
            for code in keys:
                _key(m, code)
        end = min(m.limit, time.monotonic() + (18 if keys else 60))
        while time.monotonic() < end:
            tape = m.tape()
            match = _FAILURE.search(tape)
            if match:
                break
            time.sleep(.04)
        else:
            raise ValueError('missing firmware rejection: ' + work.name)
        if trial is not None:
            prompt = tape.index(console.WARNING)
            require(b'\x1b[2J' not in tape[prompt:match.start()], 'preflight cleared the screen')
        # Firmware can start another fallback attempt. Require the failure of
        # this very boot, not a timeout, hang, menu, or unrelated device.
        first = tape[:match.start()]
        require(first.count(b'BdsDxe: starting ' + match[1] + b'\r\n') == 1 and
                first.count(console.WARNING) == int(bool(keys)) and
                match[2] == (b'Unsupported' if unsupported else b'Aborted') and
                not any(x in first for x in (b'ASSERT', b'Exception', b'failed to start')),
                'different refusal: ' + work.name)


def _damaged(image, fault, work):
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
    elif fault in ('silent', 'count', 'door'):
        # Even a self-consistent data receipt cannot substitute a different
        # supervisor or CPU transport for the EFI profile's approved one.
        offset = {'silent': 0x5b2, 'count': 0xacc, 'door': 0x712a9}[fault]
        data[supervisor+offset] ^= 1
        data[receipt+40:archive] = sha256(data[supervisor:receipt]).digest()
    elif fault in ('format', 'decoded', 'limit', 'short', 'trailer', 'block'):
        # Rehash the entire wire envelope. Each change must reach an
        # independent length, format, per-frame or plain receipt check.
        if fault == 'format':
            data[archive] ^= 1
        elif fault == 'decoded':
            data[archive+16] ^= 1
        elif fault == 'limit':
            struct.pack_into('<Q', data, archive+8, 0x20000000)
        elif fault == 'short':
            struct.pack_into('<I', data, archive+48, n-51)
        elif fault == 'trailer':
            # Supply both valid receipts for a single full chunk. Only
            # exact exhaustion of the input rules out the remaining frames.
            first, = struct.unpack_from('<I', data, archive+48)
            require(0 < first < n-52, 'need a trailing frame')
            plain = console.guest_build.run(work, 'zstd', '-qdc', data=data[archive+52:archive+52+first])
            require(len(plain) == 32 << 20 and plain.startswith(b'070701'), 'bad first chunk')
            struct.pack_into('<Q', data, archive+8, len(plain))
            data[archive+16:archive+48] = sha256(plain).digest()
        else:
            data[archive+52] ^= 1
        data[receipt:receipt+32] = sha256(data[archive:archive+n]).digest()
    else:
        raise ValueError('unknown image fault')
    return bytes(data)


def exercise(work, image):
    """A status or text log alone cannot attest to a working shell or compositor."""
    # Reuse the admitted in-memory PE, never the firmware state, monitor
    # or medium. Reclaim each large private FAT before creating the next.
    def case(run, name, pe, *args, **options):
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            return run(Path(tmp) / name, pe, *args, **options)

    topology = [case(_session, f'cores{n}', image, iommu=False, cores=n)
                for n in (1, 2, 6, 16)]
    topology.append(case(_session, 'xps', image, iommu=True, xps=True))
    # Over-capacity is a pre-exit refusal, never a silent single-core fallback.
    case(_refusal, 'too-many', image, ('r', 'ret'), unsupported=True, cores=17)
    shell = case(_session, 'shell', image, _shell, iommu=True)
    desk = case(_session, 'desk', image, wayland.exercise, iommu=False)
    niri = case(_session, 'niri', image, test_niri_fb.exercise, iommu=True)
    controls = {'cancel': ('esc',), 'second': ('r', 'esc'), 'enter': ('ret',),
                'no-8042': ('r', 'ret')}
    for name, keys in controls.items():
        usb = name == 'no-8042'
        case(_refusal, name, image, keys, keyboard=not usb, unsupported=usb)
    case(_refusal, 'test', image, ('ret',), cores=16, xps=True, trial=True)
    case(_refusal, 'test-17', image, ('r',), cores=17, trial=False)
    case(_refusal, 'test-no-8042', image, ('ret',), keyboard=False, trial=False)
    faults = ('external', 'length', 'archive', 'supervisor', 'silent', 'count', 'door', 'format',
              'decoded', 'limit', 'short', 'trailer', 'block')
    for name in faults:
        case(_refusal, name, _damaged(image, name, work), unsupported=name in ('external', 'length'))
    return dict(guest='KVM/OVMF, not physical hardware', image_sha256=sha256(image).hexdigest(),
                shell=shell, wayland=desk, niri=niri, block_operations_after_consent=0,
                preflight={'returned': ['test', 'test-17', 'test-no-8042'], 'pass': ['test']},
                topology=topology, refused=[*controls, *faults, 'too-many'])


class Console(unittest.TestCase):
    def test_return_result(self):
        good = b'Form check: PASS. Key to return.'
        bad = b'Form check: FAIL. Key to return.'
        for label, outcome in [(good, 'passed'), (bad, 'failed')]:
            for end in (b'', b'\r\nBdsDxe: failed to start'):
                self.assertEqual(arch_window.preflight(console.WARNING + label + end),
                                 f'Preflight {outcome}.')
        for partial in (b'', good[:-1], bad[:-1], good + bad, good * 2):
            self.assertIsNone(arch_window.preflight(console.WARNING + partial))

    def test_bundle(self):
        kernel = bytes(console.efi.LOW_BYTES)
        archive = console.linux_control.newc({'/init': b'fixture'})
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp)
            actual = console.bundle(kernel, archive, work)
            frame = console.linux_control.zstd(work, archive)
            wire = (struct.pack('<8sQ', b'FRMZCP01', len(archive)) + sha256(archive).digest()
                    + struct.pack('<I', len(frame)) + frame)
            self.assertEqual(actual, struct.pack('<QQ', len(wire), 0x300058 + len(wire)) + kernel +
                             sha256(wire).digest() + bytes(8) + sha256(kernel).digest() + wire)
            for wrong in (b'', b'070701', b'x'*200, bytearray(archive)):
                with self.assertRaises(ValueError):
                    console.bundle(kernel, wrong, work)
            for wrong in (b'', kernel[:-1], kernel + b'x', bytearray(kernel)):
                with self.assertRaises(ValueError):
                    console.bundle(wrong, archive, work)
            with patch.object(console.guest_build, 'run', return_value=b'wrong'):
                with self.assertRaisesRegex(ValueError, 'bad embedded Zstd frame'):
                    console.bundle(kernel, archive, work)
            # One byte beyond the frame cut. Independent CLI decoding of
            # each exact extent must reproduce the input with no residue.
            archive = b'070701' + bytes((32 << 20) - 5)
            wire = console.bundle(kernel, archive, work)[0x300058:]
            at = 48
            for plain in (archive[:-1], archive[-1:]):
                n, = struct.unpack_from('<I', wire, at)
                at += 4
                decoded = console.guest_build.run(work, 'zstd', '-qdc', data=wire[at:at+n])
                self.assertEqual(decoded, plain)
                at += n
            self.assertEqual(at, len(wire))

    def test_separate_carrier_bounds(self):
        enc = console.linux_control
        self.assertEqual(enc.EMBEDDED_LIMIT, 0x1ffff000)
        self.assertEqual(enc._LIMIT, 64 << 20)
        files = {'/sbin/init': b'#!/bin/sh\n', '/bin/image': bytes(4096)}
        expected = enc._member(files, console=False, direct=True)[0]
        with patch.object(enc, '_LIMIT', 4096):
            with self.assertRaisesRegex(ValueError, 'too large'):
                enc._member(files, console=False, direct=True)
            self.assertEqual(enc.embedded(files), expected)
        with patch.object(enc, 'EMBEDDED_LIMIT', len(expected)-1):
            with self.assertRaisesRegex(ValueError, 'too large'):
                enc.embedded(files)

    def test_isolation(self):
        args = console.qemu(accelerated=True)
        self.assertEqual(args.count('-drive'), 1)
        self.assertEqual(args[args.index('-smp')+1], '16')
        self.assertEqual(args[args.index('-m')+1], '2560')
        for value in (True, False, 0, 18, '2', '1,sockets=1', None):
            with self.assertRaises(ValueError):
                console.qemu(cores=value)
        for flag, value in (('-qmp', 'stdio'), ('-nic', 'none'), ('-display', 'none'),
                            ('-drive', 'file=probe.fat,format=raw,if=none,id=probe,readonly=on')):
            self.assertEqual(args[args.index(flag)+1], value)
        for arg in args:
            self.assertNotRegex(arg, r'/dev/|vfio|^-net|^-fsdev|^-virtfs|^-blockdev')
        for arg in ('accelerated', 'keyboard', 'iommu'):
            with self.assertRaises(ValueError):
                console.qemu(**{arg: 'yes'})

    def test_xps_layout(self):
        args = console.qemu(accelerated=True, xps=True)
        self.assertEqual(args[args.index('-machine')+1], 'q35,max-ram-below-4g=1632M')
        self.assertEqual(args[args.index('-smp')+1], '1,maxcpus=71,sockets=1,cores=71,threads=1')
        self.assertEqual([int(a.split('=')[-1]) for a in args if a.startswith('host-x86_64-cpu,')],
                         [8, 16, 24, 32, 34, 36, 38, 40, 42, 44, 46, 64, 66, 68, 70])
        for options in [dict(xps=True), dict(xps=1, accelerated=True), dict(xps=True, accelerated=True, cores=6)]:
            with self.assertRaises(ValueError):
                console.qemu(**options)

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
        def run(directory, pe, *, accelerated, xps, paused):
            self.assertIs(pe, image)
            self.assertTrue(accelerated and xps and paused)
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
