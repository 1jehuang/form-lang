"""Pure direct-root archive capacity checks. No host tree is staged."""
from hashlib import sha256
import unittest

if __package__:
    from . import linux_control as lc, root_media as rm, system_capacity
else:
    import linux_control as lc
    import root_media as rm
    import system_capacity


INIT = {'/sbin/init': b'#!'}


class Capacity(unittest.TestCase):
    def test_full_ordinal_receipt(self):
        # Check the actual archive records, independently of the fixture's
        # arithmetic and the count of implicit tool directories.
        files, selected = system_capacity._fill({'/usr/bin/tool': b'x'}, bytes(32))
        raw = rm.expected(files)
        offset = 0
        names = []
        for _ in range(8193):
            self.assertEqual(raw[offset:offset+6], b'070701')
            size = int(raw[offset+54:offset+62], 16)
            length = int(raw[offset+94:offset+102], 16)
            start = offset + 110
            names.append('/' + raw[start:start+length-1].decode())
            offset = ((start + length + 3) & -4) + ((size + 3) & -4)
        self.assertEqual(names[-1], '/TRAILER!!!')
        self.assertEqual(len(set(names)), 8193)
        self.assertEqual(tuple(names[k-1] for k in (4095, 4096, 4097, 8191, 8192)), selected)
        rows = [f'{sha256(files[name]).hexdigest()}  {name}\n'.encode() for name in selected]
        marker, done = b'FORM CATALOG\n', b'FORM CONTROL DONE\n'
        good = marker + b''.join(rows) + done
        system_capacity.receipt(b'Kernel\r\n' + good.replace(b'\n', b'\r\n'), files, selected)
        for bad in (marker + good, rows[-1] + good, good + done, good.replace(rows[-1], b''),
                    good.replace(rows[1], rows[2]), marker + b''.join(reversed(rows)) + done):
            with self.assertRaises(ValueError):
                system_capacity.receipt(bad, files, selected)

    def test_directories(self):
        files = INIT | {f'/d{i}': None for i in range(8190)}
        self.assertIn(b'd8189', rm.expected(files))
        with self.assertRaises(ValueError):
            rm.expected(files | {'/extra': None})

    def test_implicit(self):
        files = INIT | {f'/d{i}/f': b'' for i in range(4095)}
        self.assertIn(b'd4094/f', rm.expected(files))
        with self.assertRaises(ValueError):
            rm.expected(files | {'/extra': b''})

    def test_cumulative(self):
        # sbin, init, home, var, log plus 4094 and 4093 children.
        base = INIT | {'/home': None, '/var/log': None}
        home = {f'/{i}': b'' for i in range(4094)}
        log = {f'/{i}': b'' for i in range(4093)}
        targets = ('/home', '/var/log')
        archive = rm.projected(base, home, log, targets)
        self.assertIn(b'home/4093', archive)
        self.assertIn(b'var/log/4092', archive)
        with self.assertRaises(ValueError):
            rm.projected(base, home, log | {'/extra': b''}, targets)

    def test_guest_links(self):
        links = tuple((f'/x{i}', 'sbin/init') for i in range(8190))
        self.assertIn(b'x8189', rm.expected(INIT, guest_links=links))
        with self.assertRaises(ValueError):
            rm.expected(INIT, guest_links=links + (('/extra', 'sbin/init'),))
        self.assertEqual(len(INIT), 1)

    def test_isolation(self):
        files = {f'/{i}': b'' for i in range(4097)}
        with self.assertRaises(ValueError):
            lc.newc(files)
        with self.assertRaises(ValueError):
            lc._member(files, console=False)
        for console, direct in ((False, 1), (False, None), (True, True)):
            with self.assertRaises(ValueError):
                lc._member(INIT, console=console, direct=direct)
        rm.expected(INIT | {'/bin': lc.Link('usr/bin')})
        with self.assertRaises(ValueError):
            rm.expected(INIT | {'/bin': lc.Link('usr/lib')})


if __name__ == '__main__':
    unittest.main()
