"""Station editor transcript with synthetic wire and panel bytes only."""
import hashlib
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, call, patch

if __package__:
    from . import test_station as station
    from .test_editor_row import fixture
else:
    import test_station as station
    from test_editor_row import fixture


def frame(tag, data):
    return pack('<BH', tag, len(data)) + data


def transcript():
    def key(code, down):
        return dict(type='key', data=dict(down=down, key=dict(type='qcode', data=code)))

    calls = [call('query-pci')]
    for code in 'a d left x b left left delete right'.split():
        calls.append(call('input-send-event', events=[key(code, True), key(code, False)]))
    for modifier, code in [('shift', 'c'), ('ctrl', 'x')]:
        calls.append(call('input-send-event', events=[key(modifier, True), key(code, True)]))
        calls.append(call('input-send-event', events=[key(code, False), key(modifier, False)]))
    for index, name in [(6, 'typo.raw'), (13, 'corrected.raw')]:
        calls.insert(index, call('pmemsave', val=0x8000000000 + 64 * 12288,
                                 size=16 * 12288, filename=name))
    return calls


class StationEditor(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.wire = self.root / 'wire'
        self.banner = frame(3, station.live_console._BANNER)
        self.wire.write_bytes(self.banner + frame(1, b'FORM TTY ARMED\n'))
        prompt = station.console_nano.Prompt
        self.keys = prompt.__new__(prompt)
        self.keys._letters = 'abcd'
        self.pictures = {}
        self.rows = {}
        self.expected = {}
        for label, text in [('typo', 'axbd'), ('corrected', 'abCd')]:
            raw, rgb = fixture(text)
            self.rows[label + '.raw'] = raw
            self.expected[label] = dict(pixels=10240, text_sha256=hashlib.sha256(rgb).hexdigest())
        self.bar = dict(bar=2, type='memory', address=0x8000000000, size=256 << 20,
                        prefetch=True, mem_type_64=True)
        self.calls = transcript()
        self.bad_reply = None
        self.monitor = Mock()
        self.monitor.remaining.return_value = 1
        self.monitor.process.poll.side_effect = [None, None]
        self.monitor.command.side_effect = self.command

    def command(self, name, **args):
        index = self.monitor.command.call_count - 1
        self.assertEqual(call(name, **args), self.calls[index])
        if name == 'query-pci':
            device = dict(bus=0, slot=9, function=0, id=dict(vendor=6966, device=5),
                          class_info={'class': 255}, regions=[self.bar])
            return [dict(bus=0, devices=[device])]
        if name == 'pmemsave':
            filename = args['filename']
            (self.root / filename).write_bytes(self.rows[filename])
        if index == len(self.calls) - 1:
            with self.wire.open('ab') as stream:
                stream.write(frame(1, b'FORM CONTROL DONE\n'))
        return None if index == self.bad_reply else {}

    def interact(self):
        with patch.object(station.time, 'sleep'):
            return station._interact(self.monitor, self.wire, self.keys, pictures=self.pictures)

    def reject(self, count):
        with self.assertRaises(ValueError):
            self.interact()
        self.assertEqual(self.monitor.command.call_args_list, self.calls[:count])
        self.assertEqual(self.pictures, {'typo': self.expected['typo']} if count > 7 else {})

    def test_edit(self):
        self.assertTrue(self.interact().done)
        self.assertEqual(self.monitor.command.call_args_list, self.calls)
        self.assertEqual(self.pictures, self.expected)

    def test_unarmed(self):
        self.wire.write_bytes(self.banner + frame(1, b'FORM TTY ARMED!\n'))
        self.reject(0)

    def test_invalid_challenge(self):
        self.keys._letters = 'axcd'
        self.reject(0)

    def test_wrong_bar(self):
        self.bar['address'] += 1
        self.reject(1)

    def test_unacknowledged_typo(self):
        self.bad_reply = 5
        self.reject(6)

    def test_stale_typo(self):
        (self.root / 'typo.raw').write_bytes(self.rows['typo.raw'])
        self.reject(6)

    def test_short_typo(self):
        self.rows['typo.raw'] = self.rows['typo.raw'][:-1]
        self.reject(7)

    def test_premature_correction(self):
        self.rows['typo.raw'] = self.rows['corrected.raw']
        self.reject(7)

    def test_failed_correction(self):
        self.rows['corrected.raw'] = self.rows['typo.raw']
        self.reject(14)

    def test_bad_capture_reply(self):
        self.bad_reply = 13
        self.reject(14)


if __name__ == '__main__':
    unittest.main()
