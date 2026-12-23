"""Coherent allocator and plan mutations must fail even after repinning."""
import os
from pathlib import Path
import tempfile
import unittest

import test_trap_barrier as frames


class Arena(unittest.TestCase):
    _valid_frame = frames.TrapBarrier._valid_frame
    _assert_repinned_rejected = frames.TrapBarrier._assert_repinned_rejected

    def test_arena(self):
        cases = (
            ('cursor = cursor + bytes', 'cursor = cursor + cursor',
             'plus cursor rounded', 'plus cursor cursor'),
            ('call kZero ptr bytes', 'call kZero ptr cursor',
             'clear ptr rounded', 'clear ptr (plus cursor rounded)'),
            ('bytes = bytes + 4095', 'bytes = bytes + 4094',
             'plus requested (lit 0xfff)', 'plus requested (lit 0xffe)'),
            ('if bytes > room goto bad\nptr', 'if bytes > limit goto bad\nptr',
             'lt room rounded', 'lt limit rounded'),
        )
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            self.cwd = Path(tmp)
            baseline = self._valid_frame('Supervisor')
            for old, new, plan, replacement in cases:
                with self.subTest(mutation=new):
                    for name, marker, before, after in (
                        ('Supervisor', 'proc kAlloc bytes', old, new),
                        ('AdapterFlow', 'def Plan_kAlloc ', plan, replacement),
                    ):
                        path = self.cwd / (name + '.form')
                        prefix, body = (frames.HERE / path.name).read_text().split(marker)
                        self.assertIn(before, body)
                        path.write_text(prefix + marker + body.replace(before, after, 1))
                    profile = self.cwd / 'Architecture.form'
                    profile.write_bytes((frames.HERE / profile.name).read_bytes())
                    self._assert_repinned_rejected(baseline, b'ArenaChecked')


if __name__ == '__main__':
    unittest.main()
