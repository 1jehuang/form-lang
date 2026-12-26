"""In-memory fixtures only. Never run the generated shell."""
import unittest

if __package__:
    from . import linux_control, root_probe
else:
    import linux_control
    import root_probe


KEY = b'0123456789abcdef' * 2
TARGET = b'Reached target Form control target.\n'
LINE = b'FORM FILES ' + KEY + b' 700:600:400:440:550\n'
LIVE = b'FORM LIVE 1\n'
ROOT = '/etc/验证'


class ProbeTest(unittest.TestCase):
    def test_tree(self):
        tree = {}
        snippet = root_probe.install(tree, KEY)
        self.assertEqual(snippet, root_probe.install({}, b'a' * 32))
        self.assertNotIn(KEY, snippet)
        self.assertTrue(snippet.endswith(b'\n'))
        long_name = '界' * 85
        self.assertEqual(len(long_name.encode()), 255)
        self.assertEqual(len(tree), 5)
        for suffix, mode, data in [('', 0o700, None), ('/naïve', 0o600, b'A/' + KEY + b'\n'),
                                   ('/nai\u0308ve', 0o400, b'B/' + KEY + b'\n'),
                                   ('/' + long_name, 0o440, b'boundary\n'),
                                   ('/run', 0o550, b'#!/bin/sh\nexit 0\n')]:
            path = ROOT + suffix
            self.assertEqual(linux_control._entry(tree[path]), (data, mode))
            self.assertIn(f"'{path}'".encode(), snippet)
        self.assertEqual(snippet.count(b"/usr/bin/stat -c '%a' -- "), 1)
        query = snippet.split(b"/usr/bin/stat -c '%a' -- ")[1].split(b')')[0]
        self.assertEqual(query, ' '.join(f"'{p}'" for p in tree).encode())
        self.assertIn(b"'700\n600\n400\n440\n550'", snippet)
        self.assertIn(f"\n'{ROOT}/run' || exit 1\n".encode(), snippet)
        self.assertEqual(snippet.count(b'FORM FILES '), 1)
        with self.assertRaises(ValueError):
            linux_control._entry(linux_control.Mode(b'plain', 0o550))

    def test_unterminated_status(self):
        # A console repaint does not necessarily end with a newline. The
        # emitter, not the validator, must separate the receipt from it.
        status = TARGET + b'\x1bM\r\x1b[K[ *** ] A start job is running'
        self.assertFalse(root_probe.check(status + LINE + LIVE, KEY))
        snippet = root_probe.install({}, KEY)
        self.assertIn(br"printf '\nFORM FILES %s 700:600:400:440:550\n'", snippet)
        self.assertTrue(root_probe.check(status + b'\n' + LINE + LIVE, KEY))
        self.assertFalse(root_probe.check(status + b'\n' + LINE + LINE + LIVE, KEY))

    def test_conflicts(self):
        for path in ('/etc', ROOT, ROOT + '/other'):
            tree = {path: b'occupied'}
            with self.assertRaises(ValueError):
                root_probe.install(tree, KEY)
            self.assertEqual(tree, {path: b'occupied'})

    def test_challenge(self):
        for bad in (KEY.upper(), KEY[:-1], KEY + b'\n', b'g' * 32, KEY.decode(), bytearray(KEY)):
            with self.assertRaises(ValueError):
                root_probe.install({}, bad)
            self.assertFalse(root_probe.check(TARGET + LINE + LIVE, bad))

    def test_receipt(self):
        styled = LINE.replace(b'FILES', b'FI\x1b[0mLES')
        for end in (b'\n', b'\r\n'):
            self.assertTrue(root_probe.check((TARGET + LINE + LIVE).replace(b'\n', end), KEY))
        for line in (styled, LINE + styled, LINE * 2, b' ' + LINE, LINE[:-1],
                     LINE.replace(KEY, b'a' * 32), LINE.replace(b'440', b'777'),
                     LINE[:-1] + b'\r\r\n', b''):
            self.assertFalse(root_probe.check(TARGET + line + LIVE, KEY))
        for data in (LINE + TARGET + LIVE, TARGET + LIVE + LINE, LINE + LIVE, TARGET + LINE):
            self.assertFalse(root_probe.check(data, KEY))
