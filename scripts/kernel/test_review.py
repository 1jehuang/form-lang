"""Private resident predictor wire contract, independent of the guest and host codec."""
import os
import struct
import subprocess
import unittest

import machine


UNIT = 10**9
BIAS = 1 << 63
READY = b'FORM16\nREADY' + struct.pack('<Q', 93)


def frame(body):
    return struct.pack('<H', len(body)) + body


STOP = frame(b'\0\0')


def row(epoch, fuel, stamp=None, credit=None):
    account = struct.pack('<QQ', epoch, fuel)
    if stamp is None:
        return account + b'\0'
    return account + struct.pack('<BQQ', 1, stamp + BIAS, credit)


def packet(epoch, code=b'\x01'):
    return frame(struct.pack('<QBBH', epoch, 0, 8, len(code)) + code)


def record(number, owner, epoch, fuel, tag=3, value=9):
    return struct.pack('<QQBBBQQ', 93, number, owner, tag, value, epoch, fuel)


def marker(name, count):
    return name + struct.pack('<Q', count)


HEADER = frame(struct.pack('<QHQQ', 93, 1, 0, 3))
EMPTY = row(0, 3)
START = HEADER + frame(EMPTY)
FIRST = frame(b'\x01\0' + packet(0))
PAID = row(1, 2, -9, 7*UNIT)
PROVISIONAL = READY + record(1, 0, 1, 2) + marker(b'NEXT', 1)


class Review(unittest.TestCase):
    def check_wire(self, message, expected, *, accepted):
        out = subprocess.run([machine.CHECKER], timeout=10, capture_output=True,
                             env=os.environ | {'LEAN_NUM_THREADS': '1'}, input=message)
        self.assertEqual(out.stdout, expected, out.stderr)
        if accepted:
            self.assertEqual(out.returncode, 0, out.stderr)
        else:
            self.assertNotEqual(out.returncode, 0)

    def test_stop_and_partial_frames(self):
        self.check_wire(START + STOP, READY + marker(b'DONE', 0), accepted=True)
        for prefix, part, expected in [(HEADER, frame(EMPTY), b''), (START, FIRST, READY),
                                       (START + FIRST, FIRST, PROVISIONAL),
                                       (START + FIRST*2, frame(PAID), PROVISIONAL)]:
            for cut in (0, 1, len(part)-1):
                with self.subTest(offset=len(prefix), cut=cut):
                    self.check_wire(prefix + part[:cut], expected, accepted=False)

    def test_diagnostic_then_paid(self):
        stale = frame(b'\x01\0' + packet(1))
        prefix = START + stale*2
        output = READY + record(1, 0, 0, 3, 0, 0) + marker(b'NEXT', 1)
        self.check_wire(prefix + frame(PAID) + STOP, output, accepted=False)
        self.check_wire(prefix + frame(EMPTY) + FIRST*2 + frame(PAID) + STOP,
                        output + b'\0' + record(2, 0, 1, 2) + marker(b'NEXT', 2) +
                        b'\x01' + marker(b'DONE', 2), accepted=True)

    def test_signed_clock_and_replay(self):
        second = frame(b'\x01\0' + packet(1))
        prefix = START + FIRST*2 + frame(PAID) + second*2
        output = PROVISIONAL + b'\x01' + record(2, 0, 2, 1) + marker(b'NEXT', 2)
        # A backward clock retains the previous stamp. Crossing zero adds 12 ns.
        for stamp, credit in [(-9, 6*UNIT), (3, 6*UNIT+12)]:
            self.check_wire(prefix + frame(row(2, 1, stamp, credit)) + STOP,
                            output + b'\x01' + marker(b'DONE', 2), accepted=True)
        for bad in (PAID, row(2, 1, -10, 6*UNIT), row(2, 1, -9, 7*UNIT)):
            with self.subTest(book=bad):
                self.check_wire(prefix + frame(bad) + STOP, output, accepted=False)

    def test_peak(self):
        header = struct.pack('<QH', 93, 65535) + struct.pack('<QQ', 0, 256)*16
        startup = row(0, 256, -BIAS, UNIT)*16
        batch = b'\xff\xff' + packet(0, b'\x01'*256)*16
        settled = row(1, 0, BIAS-1, 7*UNIT)*16
        self.assertEqual(tuple(map(len, (header, startup, batch, settled))), (266, 528, 4322, 528))
        replies = b''.join(record(i+1, i, 1, 0, 3, 8) for i in range(16))
        self.check_wire(frame(header) + frame(startup) + frame(batch)*2 + frame(settled) + STOP,
                        READY + replies + marker(b'NEXT', 16) + b'\x01' + marker(b'DONE', 16),
                        accepted=True)

    def test_noncanonical_or_unpaid(self):
        for bad in (EMPTY[:-1], EMPTY+b'!', EMPTY[:-1]+b'\x02', row(0, 4),
                    row(0, 3, 0, 7*UNIT+1), bytes(529)):
            with self.subTest(startup=len(bad), tail=bad[-8:]):
                self.check_wire(HEADER + frame(bad) + STOP, b'', accepted=False)
        for bad in (PAID[:-1], PAID+b'!', PAID[:16]+b'\x02'+PAID[17:], EMPTY,
                    row(1, 2), row(1, 2, -9, 7*UNIT-1), row(1, 3, -9, 7*UNIT)):
            with self.subTest(readback=bad):
                self.check_wire(START + FIRST*2 + frame(bad) + STOP, PROVISIONAL, accepted=False)

    def test_retained_batch(self):
        # Both owners could independently authorize the same debit.
        header = struct.pack('<QH', 93, 0x8001) + struct.pack('<QQ', 0, 3)*2
        prefix = frame(header) + frame(EMPTY*2) + FIRST
        suffix = frame(PAID) + STOP
        self.check_wire(prefix + FIRST + suffix, PROVISIONAL + b'\x01' + marker(b'DONE', 1),
                        accepted=True)
        body = b'\x01\0' + packet(0)
        for changed in (b'\0\x80' + packet(0), body[:-1]+b'\x02', body[:-1], body+b'!'):
            with self.subTest(copy=changed):
                self.check_wire(prefix + frame(changed) + suffix, PROVISIONAL, accepted=False)

    def test_owner_swap(self):
        header = struct.pack('<QHQQQQ', 93, 0x8001, 0, 3, 4, 5)
        batch = frame(b'\x01\x80' + packet(0) + packet(4))
        prefix = frame(header) + frame(EMPTY + row(4, 5)) + batch*2
        other = row(5, 4, -BIAS, 7*UNIT)
        output = READY + record(1, 0, 1, 2) + record(2, 15, 5, 4) + marker(b'NEXT', 2)
        self.check_wire(prefix + frame(PAID + other) + STOP,
                        output + b'\x01' + marker(b'DONE', 2), accepted=True)
        self.check_wire(prefix + frame(other + PAID) + STOP, output, accepted=False)


if __name__ == '__main__':
    unittest.main()
