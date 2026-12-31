"""Offline PCI fixtures only. Never start a guest."""
import unittest
from unittest.mock import MagicMock, patch

if __package__:
    from . import scanout
else:
    import scanout

LOW, HIGH = 0x80000000, 0xc0000000


class Alias(int):
    pass


def pci(address=LOW):
    region = dict(bar=0, type='memory', address=address, size=16 << 20)
    device = dict(class_info={'class': 0x300}, id=dict(vendor=0x1234, device=0x1111),
                  regions=[region])
    return [dict(devices=[device])]


class Aperture(unittest.TestCase):
    def test_profiles(self):
        self.assertEqual(scanout._aperture(pci()), LOW)
        for expected, other in ((LOW, HIGH), (HIGH, LOW)):
            self.assertEqual(scanout._aperture(pci(expected), expected), expected)
            self.assertRaises(ValueError, scanout._aperture, pci(other), expected)
        for bad in (None, True, str(LOW), float(LOW), Alias(HIGH), LOW + 1, LOW + 2**32):
            self.assertRaises(ValueError, scanout._aperture, pci(bad), bad)
            self.assertRaises(ValueError, scanout._aperture, pci(bad), int(bad) if isinstance(bad, Alias) else LOW)
            self.assertRaises(ValueError, scanout._aperture, pci(HIGH), bad)
            self.assertRaises(ValueError, scanout._aperture, pci(), bad)

    def test_fields(self):
        for key, bad in [('vendor', 1), ('device', 2), ('class', 0x301), ('bar', False),
                         ('bar', 1), ('type', 'io'), ('size', 8 << 20),
                         ('size', float(16 << 20)), ('address', HIGH)]:
            buses = pci()
            dev = buses[0]['devices'][0]
            record = next(r for r in (dev['id'], dev['class_info'], dev['regions'][0]) if key in r)
            record[key] = bad
            self.assertRaises(ValueError, scanout._aperture, buses)
            del record[key]
            self.assertRaises(ValueError, scanout._aperture, buses)

    def test_shape(self):
        buses = pci()
        regions = buses[0]['devices'][0]['regions']
        regions.append(dict(regions[0], address=HIGH))
        for bad in (None, [], [{}], [dict(devices=None)], pci() + pci(), buses):
            self.assertRaises(ValueError, scanout._aperture, bad)

    def test_run(self):
        keys = ('a', 's', 'up', 'd')
        challenge = scanout.packed(keys)
        directory = MagicMock()
        frame = directory.__truediv__.return_value
        frame.exists.return_value = frame.is_symlink.return_value = False
        with patch.object(scanout.subprocess, 'Popen') as spawn, \
                patch.object(scanout.tempfile, 'TemporaryFile') as errors, \
                patch.object(scanout, '_Monitor') as monitor, \
                patch.object(scanout, '_trigger', return_value=challenge), \
                patch.object(scanout.rgb_card, 'check', return_value={'pixels': 1}):
            errors.return_value.__enter__.return_value.read.return_value = b''
            spawn.return_value.__enter__.return_value.wait.return_value = 0
            for bad in ([], ['-m'], ['-m', '1G'], ['-m', '512'], ['-m', '512M'],
                        ['-m', '512', '-m', '512M'], ['-m', '1536', '-m', '1536M']):
                with self.assertRaisesRegex(ValueError, 'invalid baseline VM memory'):
                    scanout.run(directory, bad, 1, linux=True, keys=keys, expected_bar=HIGH)
            spawn.assert_not_called()
            for memory, linux in (('1536', False), ('1536M', True), ('1536', True)):
                for bar in (LOW, HIGH):
                    with self.subTest(memory=memory, linux=linux, bar=bar):
                        monitor.return_value.command.side_effect = [pci(bar), {}, {}]
                        baseline = ['-m', memory]
                        result = scanout.run(directory, baseline, 1, linux=linux, keys=keys,
                                             expected_bar=bar)
                        self.assertEqual(result, (0, dict(pixels=1, injected=challenge, bar=bar)))
                        self.assertEqual(baseline, ['-m', memory])
                        expected = '2560M' if bar == HIGH else memory
                        self.assertEqual(spawn.call_args.args[0][:2], ['-m', expected])


if __name__ == '__main__':
    unittest.main()
