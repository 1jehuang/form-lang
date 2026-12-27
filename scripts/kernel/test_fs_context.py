"""Host-only proof frames for filesystem contexts and detached mounts."""
import unittest

import test_machine


class FsContextFrames(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _check_flows = test_machine.FormArchitecture._check_flows

    def _assert_repinned_rejected(self, baseline, declaration):
        try:
            test_machine.FormArchitecture._assert_repinned_rejected(self, baseline, declaration)
        finally:
            for name in (baseline[0].decode() + '.form', 'Architecture.form'):
                (self.cwd / name).write_bytes(self.original[name])
        self.assertTrue(self.snapshot() == self.original, "Form inputs not restored")

    def snapshot(self):
        return {p.name: p.read_bytes() for p in self.cwd.glob('*.form')}

    def _valid_frame(self, module):
        baseline = test_machine.FormArchitecture._valid_frame(self, module)
        self.original = self.snapshot()
        return baseline

    def test_fs_context(self):
        self._check_flows('Storage', (
            (b'storageCall', b'op == 429 goto context', b'op == 428 goto context'),
        ))
        self._check_flows('StorageStats', (
            (b'fcCall', b'result != 1 goto unsupported', b'result == 1 goto unsupported'),
            (b'fcCall', b'result != 0 goto denied', b'result == 0 goto denied'),
            (b'fcBegin', b'flags > 1', b'flags > 2'),
            (b'fcBegin', b'fcIssue flags 28 code', b'fcIssue flags 29 code'),
            (b'fcIssue', b'fdInstall num 0 flags', b'fdInstall num 1 flags'),
            (b'fcIssue', b'store64 desc state 8', b'store64 desc desc 8'),
            (b'fcSet', b'cmd == 5 goto known', b'cmd == 7 goto known'),
            (b'fcSet', b'cmd = cmd & 0xffffffff', b'cmd = cmd & 0xfffffffe'),
            (b'fcSet_known', b'create:\nif t != 0 goto busy', b'create:\nif t == 0 goto busy'),
            (b'fcSet_known', b'key != 0 goto invalid', b'key == 0 goto invalid'),
            (b'fcSet_known', b'bits = 16', b'bits = 32'),
            (b'fcSet_known', b'bits = 128', b'bits = 64'),
            (b'fcSet_known', b'store64 desc state 8', b'store64 desc state 8\nstore64 desc state 8'),
            (b'fcMount', b'attr > 15', b'attr > 16'),
            (b'fcMount', b'state & 0x300', b'state & 0x100'),
            (b'fcMount', b'flags | 0x200000', b'flags | 2'),
            (b'fcMount', b't >= 256 goto done', b't < 256 goto done'),
            (b'fcPlace', b'dev != 3', b'dev != 4'),
            (b'fcPlace', b'dev != 4', b'dev != 3'),
            (b'fcPlace', b'state >> 16', b'state >> 15'),
            (b'fcMove', b'frame Frame_rsi', b'frame Frame_r10'),
            (b'fcMove', b'frame Frame_r10', b'frame Frame_rsi'),
            (b'fcMove', b'state & 0x700', b'state & 0x300'),
            (b'fcMove', b'r != 0 goto done', b'r == 0 goto done'),
            (b'fcMove', b'state | 0x400', b'state | 0x100'),
        ))


if __name__ == '__main__':
    unittest.main()
