"""Offline evidence and projection contracts, without fixture creation."""
from hashlib import sha256
import unittest

if __package__:
    from . import linux_control, root_media, view_files
else:
    import linux_control
    import root_media
    import view_files


BOTH = ('/home', '/var/log')
VALUES = (b'root-17', b'home-29', b'log-43')
RO = b'VIEW LINUX RO 7\n'
START = b'FORM VIEWS\n'
END = b'FORM CONTROL DONE\n'


def digest(data):
    return sha256(data).hexdigest().encode('ascii')


ROOT = digest(b'root-17') + b'  /branch/value\n'
HOME = digest(b'home-29') + b'  /home/branch/value\n'
LOG = digest(b'log-43') + b'  /var/log/branch/value\n'
FULL = START + ROOT + HOME + LOG + END


class Receipts(unittest.TestCase):
    def test_exact(self):
        for targets, rows in [((), ROOT), (BOTH[:1], ROOT + HOME),
                              (BOTH[1:], ROOT + LOG), (BOTH, ROOT + HOME + LOG),
                              (BOTH[::-1], ROOT + HOME + LOG)]:
            view_files.receipt(START + rows + END, VALUES, targets)
        view_files.receipt(RO + FULL, VALUES, BOTH, linux=True)
        serial = (b'boot\n' + RO + FULL).replace(b'\n', b'\r\n')
        view_files.receipt(serial, VALUES, BOTH, linux=True)

    def test_malformed_requests(self):
        for values in (None, list(VALUES), ([], *VALUES[1:]), (b'', *VALUES[1:])):
            with self.assertRaises(ValueError):
                view_files.receipt(FULL, values, BOTH)
        for points in (None, [*BOTH], ({},), (b'/home',)):
            with self.assertRaises(ValueError):
                view_files.receipt(RO + FULL, VALUES, points, linux=True)

    def test_corrupt_frames(self):
        swapped = (digest(b'log-43') + b'  /home/branch/value\n'
                   + digest(b'home-29') + b'  /var/log/branch/value\n')
        for bad in (FULL.replace(digest(b'root-17'), digest(b'old')),
                    START + ROOT + LOG + HOME + END, START + ROOT + swapped + END,
                    FULL.replace(b'/home/', b'/other/'), FULL.replace(LOG, LOG * 2),
                    FULL.replace(HOME, b''), FULL.replace(START, b'FORM VIEW\n'),
                    FULL.replace(END, b'FORM CONTROL OK\n'), FULL[:-1], FULL[:80],
                    FULL + b'\n', FULL + b'junk', FULL * 2):
            for linux in (False, True):
                with self.subTest(frame=bad, linux=linux), self.assertRaises(ValueError):
                    view_files.receipt((RO if linux else b'') + bad, VALUES, BOTH, linux=linux)

    def test_mount_evidence_framing(self):
        init = view_files._INIT
        self.assertEqual(init.count(b'printf '), 1)
        self.assertLess(init.index(b'test "$seen" -eq 7'), init.index(b'VIEW LINUX RO 7'))
        self.assertLess(init.index(b'sha256sum'), init.index(b'printf '))
        noise = b'[    4.03] tsc: Refined calibration\r\n'
        view_files.receipt(noise + b'\r\n' + RO + FULL, VALUES, BOTH, linux=True)
        for frame in (RO + noise + FULL, RO + b'\r\x1b[K' + FULL, RO + FULL + noise):
            with self.subTest(frame=frame), self.assertRaises(ValueError):
                view_files.receipt(frame, VALUES, BOTH, linux=True)

    def test_transport(self):
        for prefix in (b'', b'VIEW LINUX RO 3\n', RO * 2, b'boot' + RO,
                       START + RO, END + RO):
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                view_files.receipt(prefix + FULL, VALUES, BOTH, linux=True)
        for bad in (RO + FULL, FULL.replace(b'\n', b'\r\n'), b'boot\n' + FULL):
            with self.assertRaises(ValueError):
                view_files.receipt(bad, VALUES, BOTH)

    def test_challenge(self):
        for targets, rows in [(('/unknown',), ROOT), (('/home', '/home'), ROOT + HOME),
                              (list(BOTH), ROOT + HOME + LOG), (BOTH[:1], ROOT + LOG)]:
            with self.assertRaises(ValueError):
                view_files.receipt(START + rows + END, VALUES, targets)
        with self.assertRaises(ValueError):
            view_files.receipt(RO + START + ROOT + HOME + END, VALUES, BOTH[:1], linux=True)
        with self.assertRaises(ValueError):
            view_files.receipt(START + ROOT + END, (b'root-17',) * 3, ())


class Projection(unittest.TestCase):
    def setUp(self):
        self.base = {'/sbin/init': b'#!', '/home': None, '/var/log': None}

    def test_selected(self):
        base = self.base | {'/homebrew': b'h', '/var/logs': b'l'}
        for targets in ((), BOTH[:1], BOTH[1:], BOTH):
            data = root_media.projected(base, {'/leaf': b'one'}, {'/leaf': b'two'}, targets)
            for point in BOTH:
                self.assertEqual((point[1:] + '/leaf').encode() + b'\0' in data, point in targets)

    def test_invalid(self):
        for name in ('relative', '//leaf', '/a/../b', '/./x', '/a/', '/a\0b'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                root_media.projected(self.base, {name: b'x'}, {}, BOTH)
        for point in BOTH:
            missing = self.base.copy()
            del missing[point]
            for base in (missing, self.base | {point: linux_control.Mode(None, 0o750)},
                         self.base | {point: b'file'}, self.base | {point + '/leaf': b'old'},
                         self.base | {point + '/hidden': b'old'}):
                with self.subTest(base=base), self.assertRaises(ValueError):
                    root_media.projected(base, {'/leaf': b'x'}, {'/leaf': b'y'}, BOTH)

    def test_aggregate(self):
        # Five base paths including implicit /sbin and /var. Count both trees.
        for total in (4096, 4097, 8192, 8193):
            with self.subTest(total=total):
                count = total // 2
                home = {f'/{i}': b'x' for i in range(count)}
                log = {f'/{i}': b'y' for i in range(total - count - 5)}
                if total > 8192:
                    with self.assertRaises(ValueError):
                        root_media.projected(self.base, home, log, BOTH)
                else:
                    root_media.projected(self.base, home, log, BOTH)


if __name__ == '__main__':
    unittest.main()
