"""Offline QMP controls only. No guest, external image, or executable fixture."""
from contextlib import contextmanager
import os
import struct
import unittest
from unittest.mock import patch

if __package__:
    from . import smp_boot as smp
else:
    import smp_boot as smp


_BASE = 0x20005000  # deliberately not MiB aligned
_TEXT = 0x70000000
_VECTOR = 0x9f000
_HIGH = 0xffffffff80000000
_SPARSE = (0, 5, 2, 6, 4, 1)  # MADT order differs from QEMU's CPU indices


class Monitor:
    def __init__(self, roster, mode, idle):
        self.ids = sorted(roster)
        n = len(roster)
        self.rows = [{'cpu-index': i, 'thread-id': 900+i, 'qom-path': str(i)} for i in reversed(range(n))]
        self.running = True
        self.stops = 0
        self.tick = True
        self.short = False
        self.on_stop = lambda: None
        # Synthetic adapter with just the reviewed metadata and loop markers.
        rx = bytearray(smp.efi.RAW_SIZE)
        struct.pack_into('<I', rx, 0x32d, len(rx)-0x378)
        struct.pack_into('<i', rx, 0x367, 0x1d621-0x36b)
        rx[0x378:0x3a0] = bytes(range(40))
        rx[idle:idle+9] = bytes.fromhex('fb f4 fa 48 83 3f 01 75 f7')
        rx[-3:] = b'\xf4\xeb\xfd'
        self.pin = smp.efi.digest(rx)
        payload = smp.efi.DATA_FILE + 8
        self.image = bytearray(payload + 0x300058 + 512)
        self.image[1024:1024+len(rx)] = rx
        struct.pack_into('<QQ', self.image, payload, 512, 0x300058 + 512)
        struct.pack_into('<8sQ', self.image, payload + 0x300058, b'FRMZCP01', 0x1eefff)
        self.low = bytearray(0x90000)
        self.low[-4096:-4096+len(rx)-0x378] = rx[0x378:]
        for off, value in ((0x28, 0x2e), (0x6a, 0x70), (0x12a, 0x108)):
            struct.pack_into('<I', self.low, off-4096, _VECTOR+value)
        struct.pack_into('<I4xQ', self.low, 0x130-4096, _BASE, _TEXT+0x1d621)
        self.record = bytearray(0x2400)
        struct.pack_into(f'<{n}I', self.record, 0, *roster)
        struct.pack_into('<9Q', self.record, 4096, _VECTOR, 256*mode, n, _BASE+0x300000,
                         _TEXT, _TEXT+smp.efi.DATA_RVA-4096, 1, 0x32504d534d524f46, _BASE+0x2fffff)
        self.pages = bytearray(8192*(n-1))
        self.regs = {}
        for i, cpu in enumerate(roster):
            struct.pack_into('<3Q', self.record, 8192+64*i, 3, cpu, (1020-i)//n+1)
            if not i:
                continue
            p = 8192*(i-1)
            park = _BASE + 0xff000 + 4096*i
            struct.pack_into('<Q', self.pages, p, 2)
            struct.pack_into('<Q', self.pages, p+56, 10)
            struct.pack_into('<Q', self.pages, p+72, mode)
            struct.pack_into('<5Q', self.pages, p+96, park, _BASE+0x5a000+0x6000*i,
                             _BASE+0x2fffff, _BASE+0x40000000, cpu)
            self.regs[self.ids.index(cpu)] = dict(RDI=_HIGH+0x2000, RSP=_HIGH+0x5000,
                RIP=_HIGH+idle-0x378+2, RFL=0x202, CPL=0, HLT=1, CR0=0x80010033,
                CR3=park, CR4=0x630, EFER=0xd01)
        self.screen_fd = os.memfd_create('synthetic-smp')

    def work(self, j, calls, faults, slices):
        done = calls + faults + slices
        struct.pack_into('<2Q', self.pages, 8192*j+40, done, done)
        struct.pack_into('<3Q', self.pages, 8192*j+136, calls, faults, slices)

    def cmd(self, name, **kw):
        if name == 'stop' and self.running:
            self.running = False
            self.stops += 1
            if self.tick:
                for p in range(56, len(self.pages), 8192):
                    self.pages[p] += 1
            self.on_stop()
            return
        if self.running:
            raise AssertionError('observation outside stop/cont')
        if name == 'cont':
            self.running = True
        elif name == 'query-status':
            return dict(running=False)
        elif name == 'query-cpus-fast':
            return self.rows
        elif name == 'qom-get' and kw['property'] == 'apic-id':
            return self.ids[int(kw['path'])]
        elif name == 'human-monitor-command' and kw['command-line'] == 'info registers':
            i = kw['cpu-index']
            return f'\r\nCPU#{i}\r\n' + ' '.join(f'{k}={v:x}' for k, v in self.regs[i].items()) + '\r\n'
        elif name == 'pmemsave' and kw['filename'] == f'/proc/self/fd/{self.screen_fd}':
            data = {0x10000: self.low, _BASE+0x40000: self.record, 0x2f9000: self.pages}[kw['val']]
            if len(data) != kw['size']:
                raise AssertionError('unexpected guest range')
            os.pwrite(self.screen_fd, data[:-1] if self.short else data, 0)
        else:
            raise AssertionError(name)

    def observe(self):
        return smp.observe(self, self.image, len(self.ids))


@contextmanager
def guest(roster=(0, 1), mode=1, idle=0x752):
    m = Monitor(roster, mode, idle)
    try:
        with patch.object(smp.efi, 'ADAPTER', m.pin), patch.object(smp.time, 'sleep'):
            yield m
    finally:
        os.close(m.screen_fd)
        if not m.running:
            raise AssertionError('guest not resumed')


class NativeAPs(unittest.TestCase):
    def test_snapshots_and_progress(self):
        for ids in ((0,), (0, 1), _SPARSE, tuple(range(16))):
            for mode, idle in ((1, 0x752), (2, 0x759)):
                with self.subTest(ids=ids, mode=mode), guest(ids, mode, idle) as m:
                    boot = m.observe()
                    self.assertEqual(boot['apic'], list(ids))
                    self.assertEqual(boot['base'], _BASE)
                    self.assertEqual(boot['mode'], ('xAPIC', 'x2APIC')[mode-1])
                    self.assertEqual(sum(boot['cleared_mib']), 1021)
                    self.assertEqual(boot['shadows'], {c: _BASE+0x60000+0x6000*j for j, c in enumerate(ids[1:])})
                    expected = {}
                    for j, cpu in enumerate(ids[1:]):
                        m.work(j, j, 1, 1)
                        expected[cpu] = dict(started=j+2, done=j+2, ticks=1, syscalls=j, faults=1, slices=1)
                    self.assertEqual(smp.activity(m, boot), expected)
                    self.assertTrue(all(c['done'] == 0 for c in boot['counters'].values()))

    def test_retry_service_and_timer(self):
        with guest() as m:
            idle = m.regs[1]['RIP']
            def transient():
                m.pages[0] = {1: 1, 2: 3}.get(m.stops, 2)
                irq = m.stops == 3
                m.regs[1].update(HLT=int(not irq), RIP=_HIGH+0x834 if irq else idle)
            m.on_stop = transient
            self.assertEqual(m.observe()['counters'][1]['ticks'], 15)
            self.assertEqual(m.stops, 5)

    def test_missing_progress_is_bounded(self):
        for fault in ('no ticks', 'timer', 'service', 'unjoined'):
            with self.subTest(fault=fault), guest() as m:
                m.tick = fault != 'no ticks'
                m.pages[0] = {'service': 1, 'unjoined': 3}.get(fault, 2)
                m.regs[1]['HLT'] = int(fault != 'timer')
                with self.assertRaisesRegex(ValueError, 'idle snapshot'):
                    m.observe()
                self.assertLessEqual(m.stops, 16)

    def test_launch_mutations(self):
        for part, offsets in [('image', [1024, smp.efi.DATA_FILE+8, smp.efi.DATA_FILE+16,
                                       smp.efi.DATA_FILE+0x300060, smp.efi.DATA_FILE+0x300068]),
                              ('low', [n-4096 for n in (0, 0x28, 0x6a, 0x12a, 0x130, 0x134, 0x138, 0x96f)]),
                              ('record', [0, 4, 4096, 4104, 4112, 4120, 4128, 4136, 4144, 4159, 4160,
                                          8192, 8256, 8264, 8272, 8319]),
                              ('pages', [40, 48, 72, 96, 104, 112, 120, 128, 136, 144, 152])]:
            for offset in offsets:
                with self.subTest(part=part, offset=offset), guest() as m:
                    getattr(m, part)[offset] ^= 1
                    with self.assertRaises(ValueError):
                        m.observe()

    def test_invalid_monitor(self):
        for field, value in dict(RDI=0, RSP=0, RIP=_VECTOR+0xcc, RFL=2, CPL=3, CR0=0x80000033,
                                 CR3=_BASE+0x60000, CR4=0x6b0, EFER=0xd00).items():
            with self.subTest(field=field), guest() as m:
                m.regs[1][field] = value
                with self.assertRaises(ValueError):
                    m.observe()
        with guest() as m:
            del m.regs[1]['RIP']
            with self.assertRaisesRegex(ValueError, 'register report'):
                m.observe()

    def test_refusals(self):
        for fault in ('duplicate', 'short', 'fatal', 'identity', 'threads', 'no EOI'):
            with self.subTest(fault=fault), guest() as m:
                if fault == 'duplicate':
                    m.low[:4096] = m.low[-4096:]
                elif fault == 'short':
                    m.short = True
                elif fault == 'fatal':
                    m.pages[0] = 4
                elif fault == 'identity':
                    m.ids.reverse()
                elif fault == 'threads':
                    m.rows[1]['thread-id'] = m.rows[0]['thread-id']
                else:
                    m.tick = False
                    m.pages[56] = 0
                with self.assertRaises(ValueError):
                    m.observe()

    def test_negative_activity(self):
        for fault in ('one missing', 'regression', 'too many slices', 'stalled timer', 'stale lane'):
            with self.subTest(fault=fault), guest(_SPARSE) as m:
                m.work(0, 1, 1, 0)
                boot = m.observe()
                for j in range(5):
                    m.work(j, 2, 1, 0)
                if fault == 'one missing':
                    m.work(4, 0, 0, 0)
                elif fault == 'regression':
                    m.work(0, 3, 0, 0)
                elif fault == 'too many slices':
                    m.work(3, 0, 0, 2)
                elif fault == 'stalled timer':
                    m.tick = False
                else:
                    m.pages[8192+128] = 5
                with self.assertRaises(ValueError):
                    smp.activity(m, boot)


if __name__ == '__main__':
    unittest.main()
