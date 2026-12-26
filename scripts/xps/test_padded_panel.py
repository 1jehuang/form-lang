"""Generated inert BAR snapshots from the TtyJob console fixture."""
import hashlib
import unittest

if __package__:
    from . import padded_panel as panel
    from .test_text_screen import fixture
else:
    import padded_panel as panel
    from test_text_screen import fixture


PITCH = 12288
SIZE = 32 * 1024 * 1024


def snapshot(answer='abCd', pitch=PITCH, shift=0):
    image, digest = fixture(answer)
    raw = bytearray(SIZE)
    for y in range(48, 448):
        src = len(image) - (480 - y) * 1920
        dst = y * pitch + shift
        for i in range(3):
            raw[dst + i:dst + 2560:4] = image[src + 2 - i:src + 1920:3]
    return raw, digest


class Device(unittest.TestCase):
    def setUp(self):
        self.bar = dict(bar=2, type='memory', prefetch=True, mem_type_64=True,
                        address=549755813888, size=33554432)
        self.dev = dict(bus=0, slot=9, function=0, id=dict(vendor=6966, device=5),
                        class_info={'class': 255}, regions=[dict(bar=0, type='memory'),
                                                          dict(bar=1, type='io'), self.bar])
        other = dict(bus=0, slot=1, function=0, id=dict(vendor=1, device=2))
        self.bus = dict(bus=0, devices=[other, self.dev])

    def test_assigned(self):
        self.assertEqual(panel.device([self.bus]), self.bar)

    def test_topology(self):
        for reply in (None, [], (self.bus,), [None], [self.bus, self.bus],
                      [dict(bus=False, devices=[self.dev])], [dict(bus=0, devices=())],
                      [dict(bus=0, devices=[self.dev, self.dev])],
                      [dict(bus=0, devices=[self.dev, dict(self.dev, slot=8)])]):
            self.assertRaises(ValueError, panel.device, reply)

    def test_fields(self):
        regions = self.dev['regions']
        for record, changes in [
                (self.dev, dict(bus=[1, False], slot=[8, 9.0], function=[False, 1],
                                regions=[tuple(regions), regions[:2], regions + [self.bar],
                                         regions + [None]], id=[None], class_info=[[]])),
                (self.dev['id'], dict(vendor=[6966.0, 1], device=[5.0, 6])),
                (self.dev['class_info'], {'class': [255.0, 0]}),
                (self.bar, dict(address=[-1, 0, 549755813888.0, 549789368320],
                                size=[33554432.0, 4096], bar=[2.0, 3], type=['io'],
                                prefetch=[False, 1], mem_type_64=[False, 1]))]:
            for key, values in changes.items():
                original = record.pop(key)
                self.assertRaises(ValueError, panel.device, [self.bus])
                for value in values:
                    with self.subTest(key=key, value=value):
                        record[key] = value
                        self.assertRaises(ValueError, panel.device, [self.bus])
                record[key] = original


class Panel(unittest.TestCase):
    def test_reference(self):
        for answer in ('abCd', 'zyWv'):
            raw, digest = snapshot(answer)
            self.assertEqual(panel.check(bytes(raw), answer), dict(
                width=2880, height=1800, pitch=PITCH, pixels=256000,
                text_sha256=digest, raw_sha256=hashlib.sha256(raw).hexdigest()))

    def test_layout(self):
        for pitch, shift in [(11520, 0), (PITCH, 4), (PITCH, PITCH)]:
            with self.subTest(pitch=pitch, shift=shift):
                raw, _ = snapshot(pitch=pitch, shift=shift)
                self.assertRaises(ValueError, panel.check, bytes(raw), 'abCd')

    def test_damage(self):
        raw, _ = snapshot()
        lit = raw.index(255)
        row = 48 * PITCH
        for offset in [*range(lit, lit + 4), row - 1, row, row + 2560,
                       row + 11520, row + PITCH - 1, 447 * PITCH + 2559,
                       448 * PITCH, 1800 * PITCH - 1, 1800 * PITCH, SIZE - 1]:
            with self.subTest(offset=offset):
                raw[offset] ^= 1
                self.assertRaises(ValueError, panel.check, bytes(raw), 'abCd')
                raw[offset] ^= 1

    def test_input(self):
        raw, _ = snapshot()
        self.assertRaises(ValueError, panel.check, raw, 'abCd')
        raw = bytes(raw)
        for answer in ('abCe', 'abcd', None):
            self.assertRaises(ValueError, panel.check, raw, answer)
        self.assertRaises(ValueError, panel.check, raw[:-1], 'abCd')
        self.assertRaises(ValueError, panel.check, raw + b'\0', 'abCd')


if __name__ == '__main__':
    unittest.main()
