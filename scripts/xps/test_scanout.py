"""Bounded pipe and PCI controls for the private display VM, no guest needed."""
import io
import json
import os
from pathlib import Path
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import boot_volume, scanout
else:
    import boot_volume, scanout


class Scanout(unittest.TestCase):
    def monitor(self, *lines, end=None):
        read, write = os.pipe()
        stream = os.fdopen(read, 'rb', buffering=0)
        self.addCleanup(stream.close)
        with os.fdopen(write, 'wb') as out:
            for item in lines:
                out.write(json.dumps(item).encode() + b'\r\n')
        proc = SimpleNamespace(stdin=io.BytesIO(), stdout=stream)
        return scanout._Monitor(proc, time.monotonic() + 2 if end is None else end)

    def test_buffered_replies_and_events(self):
        m = self.monitor({'QMP': {}}, {'event': 'RESUME'},
                         {'id': 'qmp_capabilities', 'return': {}},
                         {'id': 'screendump', 'return': {}})
        self.assertEqual(m.command('screendump', filename='card.ppm'), {})
        first, last = map(json.loads, m.process.stdin.getvalue().splitlines())
        self.assertEqual(first['execute'], 'qmp_capabilities')
        self.assertEqual(last, {'execute': 'screendump', 'id': 'screendump',
                                'arguments': {'filename': 'card.ppm'}})
        with self.assertRaisesRegex(ValueError, 'truncated'):
            m.receive()

    def test_virtual_keys(self):
        keys = ('q', 'left', 'z', 'f')
        self.assertEqual(scanout.packed(keys), 0x10692c21)
        for _ in range(24):
            self.assertGreater(scanout.packed(scanout.keyset()), 0)
        m = self.monitor({'QMP': {}}, {'id': 'qmp_capabilities', 'return': {}},
                         {'id': 'input-send-event', 'return': {}})
        for bad in ((), ('q',), ('a', 'q', 's', 'x'), ('a', 'a', 'q', 'up'),
                    ('right', 'down', 'g', 'q'), ('ctrl', 'alt', 'q', 'left')):
            with self.assertRaises(ValueError):
                scanout._send(m, bad)
        self.assertEqual(scanout._send(m, keys), 0x10692c21)
        _, command = map(json.loads, m.process.stdin.getvalue().splitlines())
        self.assertEqual(command['execute'], 'input-send-event')
        self.assertEqual(command['arguments']['events'], [
            {'type': 'key', 'data': {'down': down, 'key': {'type': 'qcode', 'data': k}}}
            for k in keys for down in (True, False)])

    def test_inject_once_after_ready(self):
        with tempfile.TemporaryDirectory() as tmp:
            for name in ('wire', 'serial'):
                path = Path(tmp) / name
                path.write_bytes(b'ROUTE ready=00000000')
                writes = iter([b'00000001\r\n', b'more', b'FORM CONTROL DONE\n'])
                m = self.monitor({'QMP': {}}, {'id': 'qmp_capabilities', 'return': {}},
                                 {'id': 'input-send-event', 'return': {}})
                def advance():
                    with path.open('ab') as stream:
                        stream.write(next(writes))
                m.process.poll = advance
                with patch.object(scanout.time, 'sleep'):
                    self.assertEqual(scanout._trigger(m, path, ('q', 'left', 'z', 'f')), 0x10692c21)
                # A completed transcript is not a live injection receipt.
                self.assertEqual(scanout._trigger(m, path, ('f', 'up', 'z', 'q')), 0)

    def test_bad_monitor(self):
        with self.assertRaisesRegex(RuntimeError, 'timeout'):
            self.monitor(end=0)
        with self.assertRaisesRegex(ValueError, 'greeting'):
            self.monitor({'return': {}})
        for response in ([], {}, {'id': 'query-pci', 'return': {}},
                         {'id': 'qmp_capabilities', 'return': {}, 'error': {}}):
            with self.subTest(response=response), self.assertRaises(ValueError):
                self.monitor({'QMP': {}}, response)
        with self.assertRaisesRegex(ValueError, 'excess'):
            self.monitor({'QMP': {}}, *([{'event': 'RESET'}] * 64))

    def test_aperture(self):
        bar = dict(bar=0, type='memory', address=0x80000000, size=16 << 20)
        vga = dict(class_info={'class': 0x300}, id=dict(vendor=0x1234, device=0x1111), regions=[bar])
        scanout._aperture([dict(devices=[vga])])
        for bad in ([], [vga, vga], [dict(vga, regions=[bar, bar])],
                    [dict(vga, id=dict(vendor=0x1234, device=0x1112))]):
            with self.assertRaises(ValueError):
                scanout._aperture([dict(devices=bad)])
        for key, value in dict(bar=1, type='io', address=0xc0000000, size=8 << 20).items():
            with self.subTest(k=key), self.assertRaises(ValueError):
                scanout._aperture([dict(devices=[dict(vga, regions=[dict(bar, **{key: value})])])])

    def test_no_reuse(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(scanout.subprocess, 'Popen') as run:
            directory = Path(tmp)
            path = directory / 'card.ppm'
            path.symlink_to('missing')
            for _ in range(2):
                with self.assertRaisesRegex(ValueError, 'stale'):
                    scanout.run(directory, [], 1, linux=False, keys=scanout.keyset())
                path.unlink()
                path.touch()
            run.assert_not_called()

    def test_display_entry(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            boot_volume._gpt(base / 'nvme.raw')
            boot_volume.populate(base, b'kernel', b'initramfs', display=True)
            entry = boot_volume.run(base, 'mtype', '-i', 'nvme.raw@@1048576',
                                    '::/loader/entries/arch.conf')
            self.assertEqual(entry.splitlines()[-1], b'options ' + boot_volume.CMDLINE.encode()
                             + b' fbcon=nodefer')


if __name__ == '__main__':
    unittest.main()
