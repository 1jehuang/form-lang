"""Offline only: treat guest payload as data."""
import unittest
from unittest.mock import patch

if __package__:
    from . import compare, hard_init
else:
    import compare, hard_init

TOKEN = 'ab' * 16
REPORT = (b'HARD entry=2\nHARD empty=2\nHARD initial=3\nHARD shared=3\n'
          b'HARD remaining=2\nHARD last=1\nHARD independent=1\n'
          b'HARD held=changed:' + TOKEN.encode() + b'\nFORM CONTROL DONE\n')


class HardInit(unittest.TestCase):
    def test_receipt(self):
        expected = dict(entry=2, empty=2, initial=3, shared=3, remaining=2,
                        last=1, independent=1, held='changed:' + TOKEN)
        for end in (b'\n', b'\r\n'):
            data = b'boot\n' + REPORT.replace(b'\n', end) + b'noise\n'
            self.assertEqual(hard_init.receipt(data, challenge=TOKEN), expected)

    def test_reject(self):
        bad = [REPORT[:-1], REPORT + b'HARD unknown=0\n',
               REPORT.replace(b'entry=2', b'entry=02'),
               REPORT.replace(b'initial=3', b'initial=2'),
               REPORT.replace(b'entry=2', b'entry=\x1b[32m2'),
               REPORT.replace(b'HARD entry', b'echo HARD entry'),
               REPORT.replace(b'changed:', b'changed:\x00'),
               REPORT.replace(b'HARD entry=2\nHARD empty=2', b'HARD empty=2\nHARD entry=2')]
        for row in REPORT.splitlines(keepends=True):
            bad.extend((REPORT.replace(row, b''), row + REPORT, REPORT + row))
            if row.startswith(b'HARD '):
                bad.append(REPORT.replace(row, b'') + row)
        for data in bad:
            with self.subTest(data=data), self.assertRaises(ValueError):
                hard_init.receipt(data, challenge=TOKEN)
        for challenge in ('cd' * 16, TOKEN.upper(), TOKEN[:-1], TOKEN + '\n', None):
            with self.assertRaises(ValueError):
                hard_init.receipt(REPORT, challenge=challenge)

    def test_inputs(self):
        arch = {'/bin/sh': b'inert'}
        with (patch.object(compare, '_images', return_value=(None, None)),
              patch.object(compare, 'PROBES', {}),
              patch.object(compare, '_desktop', return_value=({}, None)) as desktops,
              patch.object(compare.arch_userspace, 'files', return_value=arch),
              patch.object(compare.arch_userspace, 'hard_files', create=True, return_value=arch) as closure,
              patch.object(hard_init.os, 'urandom', side_effect=[bytes.fromhex(TOKEN), bytes(16)]) as random,
              patch('subprocess.Popen', side_effect=AssertionError('unexpected command'))):
            files, parse = compare._inputs(None, None)[2]['hardlinks']
            self.assertEqual([c.args for c in desktops.call_args_list],
                             [(None, name) for name in compare.DESKTOP])
            closure.assert_called_once_with()
            random.assert_called_once_with(16)
            self.assertEqual(parse(REPORT)['held'], 'changed:' + TOKEN)
            with self.assertRaises(ValueError):
                hard_init.case(arch)[1](REPORT)
        groups = (('/boot-entry', '/init'), ('/a', '/b', '/c'), ('/empty1', '/empty2'))
        self.assertEqual(files['/boot-entry'], files['/init'])
        self.assertIn(TOKEN.encode(), files['/init'])
        self.assertNotIn(b'@TOKEN@', files['/init'])
        for name in (*groups[1], '/copy'):
            self.assertEqual(files[name], TOKEN.encode())
        for name in groups[2]:
            self.assertEqual(files[name], b'')
        with (patch.object(compare.linux_control, 'newc', return_value=b'raw') as encode,
              patch.object(compare.linux_control, 'zstd', return_value=b'packed') as compress):
            self.assertEqual(compare.carrier('hardlinks', files, None), (b'packed', b'raw'))
            encode.assert_called_once_with(files, groups=groups)
            compress.assert_called_once_with(None, b'raw')
