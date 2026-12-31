"""Compile-only and synthetic QMP controls. The ELF is never a host program."""
import os
from pathlib import Path
import struct
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import ap_threads as ap
else:
    import ap_threads as ap


SPARSE = (0, 1, 2, 4, 5, 6)


def _regs(index, **changes):
    fields = dict(RIP=0x50002c, RSP=0x404000 + index * 0x4000, RDI=0x4150544800000000 + index,
                  RSI=index + 1, CPL=3, CR3=0x800000 + index * 0x1000, HLT=0, RFL=0x202)
    fields.update(changes)
    return f'\r\nCPU#{index}\r\n' + ' '.join(f'{k}={v:x}' for k, v in fields.items()) + '\r\n'


class Monitor:
    """Only these QMP operations are allowed. Never consult a real monitor."""
    def __init__(self, ids, *frames):
        self.ids = ids
        self.frames = frames
        self.stops = 0
        self.running = True

    def cmd(self, name, **kw):
        if name == 'query-cpus-fast':
            return [{'cpu-index': i, 'qom-path': str(i)} for i in range(len(self.ids))]
        if name == 'qom-get' and kw['property'] == 'apic-id':
            return self.ids[int(kw['path'])]
        if name == 'stop' and self.running:
            self.running = False
            self.stops += 1
        elif name == 'query-status':
            return dict(running=self.running)
        elif name == 'human-monitor-command' and not self.running and kw['command-line'] == 'info registers':
            i = kw['cpu-index']
            return self.frames[(self.stops - 1) % len(self.frames)].get(i, _regs(i, RIP=0x100000))
        elif name == 'cont' and not self.running:
            self.running = True
        else:
            raise AssertionError(name)


class GuestThreads(unittest.TestCase):
    def test_masks(self):
        for ids, mask in [([0], '0001'), ((0, 1), '0003'), (SPARSE, '0077'), (range(16), 'ffff')]:
            self.assertEqual(ap.command(ids), 'ap-threads ' + mask)
            self.assertEqual(ap.expected(ids),
                             f'ap-threads ok apic={mask} sum=00000004ec0000d2 tls fp trap tick pages')
        for ids in ([], [1], [False], [0, 0], [0, -1], [0, '1'], [0, 128], range(17)):
            with self.assertRaises(ValueError):
                ap.command(ids)

    def test_xps_mask(self):
        expected = '00000000000000550000555501010101'
        self.assertEqual(ap.command(ap.XPS_IDS), 'ap-threads ' + expected)
        self.assertEqual(ap.expected(ap.XPS_IDS).splitlines(),
                         ['ap-threads ok apic=' + expected + ' sum=00000004ec0000d2',
                          'tls fp trap tick pages'])
        self.assertEqual(ap.mismatch(ap.XPS_IDS),
                         ('ap-threads ' + expected[:-1] + '3; echo status=$?',
                          'ap-threads FAIL apic=' + expected))
        self.assertNotEqual(ap.command((0, 64)), ap.command((0,)))
        self.assertEqual(ap.command((0, 127)), 'ap-threads 8' + '0'*30 + '1')
        slots = {i: i for i in ap.XPS_IDS}
        ap.check_indices(slots)
        for wrong in (dict(zip(ap.XPS_IDS, range(16))), {**slots, 64: 0}, {**slots, 66: 70, 70: 66}):
            with self.assertRaises(ValueError):
                ap.check_indices(wrong)

    def test_wrong_mask(self):
        for ids, wrong, actual in [([0], '0003', '0001'), ([0, 1], '0001', '0003'),
                                   (SPARSE, '0075', '0077'), (range(16), 'fffd', 'ffff')]:
            self.assertEqual(ap.mismatch(ids), (f'ap-threads {wrong}; echo status=$?',
                                                 'ap-threads FAIL apic=' + actual))
        with self.assertRaises(ValueError):
            ap.mismatch([0, 0])

    def test_layout(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            files = ap.files(Path(tmp))
            self.assertEqual(list(files), ['/usr/bin/ap-threads'])
            self.assertEqual(list(Path(tmp).iterdir()), [])
        elf = files['/usr/bin/ap-threads']
        table, = struct.unpack_from('<Q', elf, 32)
        stride, count = struct.unpack_from('<HH', elf, 54)
        slot, = [p for p in range(table, table + count * stride, stride)
                 if struct.unpack_from('<Q', elf, p+16)[0] == 0x500000]
        for off, fmt, value in [(16, 'H', 3), (slot+4, 'I', 7), (slot+16, 'Q', 0x480000),
                                (slot+16, 'Q', 0x510000), (slot+32, 'Q', 1)]:
            damaged = bytearray(elf)
            struct.pack_into('<' + fmt, damaged, off, value)
            with self.assertRaises(ValueError):
                ap._layout(damaged)

    def test_frozen_coverage(self):
        for ids in ((0,), (0, 1), SPARSE, tuple(range(16))):
            frames = [{0: _regs(0), i: _regs(i)} for i in range(1, len(ids))] or [{0: _regs(0)}]
            m = Monitor(ids, *frames)
            shadows = {cpu: 0x800000 + 4096*i for i, cpu in enumerate(ids) if cpu}
            with patch.object(ap.time, 'sleep'):
                result = ap.observe(m, ids, shadows=shadows)
            self.assertEqual(result['stops'], len(frames))
            self.assertEqual(set().union(*result['frames']), set(ids))
            self.assertTrue(all(0 in frame for frame in result['frames']))
            self.assertTrue(m.running)

    def test_absence_is_not_concurrency(self):
        for live in [[{0: _regs(0)}, {1: _regs(1)}], [{0: _regs(0), 1: _regs(1, RDI=0)}],
                     [{0: _regs(0), 1: _regs(1, RIP=0x500059)}]]:
            m = Monitor([0, 1], *live)
            with patch.object(ap.time, 'sleep'), self.assertRaisesRegex(ValueError, 'missing simultaneous'):
                ap.observe(m, m.ids)
            self.assertTrue(m.running)
            self.assertLessEqual(m.stops, 256)

    def test_timed_sampling(self):
        # A lone AP starts the dense cadence, but cannot earn credit. The
        # monitor keeps that cadence through a subsequent empty frame.
        both = {0: _regs(0), 1: _regs(1)}
        m = Monitor([0, 1], {}, {1: _regs(1)}, {}, both)
        with patch.object(ap.time, 'sleep') as sleep:
            result = ap.observe(m, m.ids)
        self.assertEqual(result['stops'], 4)
        self.assertEqual([set(f) for f in result['frames']], [{0, 1}])
        startup, active, gap = [c.args[0] for c in sleep.call_args_list]
        self.assertTrue(0 < active < startup and 0 < gap < startup)
        self.assertTrue(m.running)

        # A complete pair one stop past either limit must never count.
        for limit, clock in [(1, [0, 0, 10]), (256, [0] * 257)]:
            m = Monitor([0, 1], *([{0: _regs(0)}] * limit), both)
            with patch.object(ap.time, 'monotonic', side_effect=clock), \
                    patch.object(ap.time, 'sleep'), self.assertRaisesRegex(ValueError, 'missing simultaneous'):
                ap.observe(m, m.ids)
            self.assertTrue(m.running)
            self.assertEqual(m.stops, limit)

    def test_bad_sample_resumes(self):
        for invalid in [_regs(0), 'CPU#1\r\n', _regs(1, CPL=0), _regs(1, HLT=1), _regs(1, RFL=2),
                        _regs(1, CR3=0x800000), _regs(1, CR3=1), _regs(1, RSP=0x404000),
                        _regs(1, RDI=0x4150544800000000, RSI=1), _regs(1, RSI=19)]:
            m = Monitor([0, 1], {0: _regs(0), 1: invalid})
            with self.assertRaises(ValueError):
                ap.observe(m, m.ids)
            self.assertTrue(m.running)
            self.assertEqual(m.stops, 1)

    def test_wrong_topology_or_root(self):
        m = Monitor([0, 1], {0: _regs(0), 1: _regs(1)})
        with self.assertRaisesRegex(ValueError, 'identities'):
            ap.observe(m, [0, 2])
        with self.assertRaisesRegex(ValueError, 'stopped'):
            ap.sample(m, {0: 0, 1: 1})
        with self.assertRaisesRegex(ValueError, 'root'):
            ap.observe(m, [0, 1], shadows={1: 0x900000})
        self.assertTrue(m.running)


if __name__ == '__main__':
    unittest.main()
