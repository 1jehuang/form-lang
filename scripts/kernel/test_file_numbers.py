"""Host-only proof frames for proc open-file counts and ceilings."""
import unittest

import test_machine


class FileNumbers(unittest.TestCase):
    setUp = test_machine.FormArchitecture.setUp
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected
    _check_flows = test_machine.FormArchitecture._check_flows

    def test_accounting(self):
        self._check_flows('ProcSystem', (
            (b'procFilesUsed', b'p = p + 4096', b'p = p + 4104'),
            (b'procFilesUsed', b'left = 256', b'left = 255'),
            (b'procFilesUsed', b'used = 1', b'used = 0'),
            (b'procFilesUsed_scan', b'load64 p 32', b'load64 p 24'),
            (b'procFilesUsed_scan', b'p = p + 40\n', b'p = p + 32\n'),
            (b'procFilesUsed_scan', b'used = used + 1', b'used = used + refs'),
            (b'procFilesRead', b'procNumber out n', b'procNumber out 0'),
            (b'procFilesRead', b'procByte out 48', b'procByte out 49'),
            (b'procFilesRead', b'procNumber out 256', b'procNumber out 255'),
            (b'procFilesRead', b'0x80000101 goto maximum', b'0x80000102 goto maximum'),
        ))

    def test_registration(self):
        self._check_flows('ProcBoot', (
            (b'procFilesBoot', b'store64 t v 200', b'store64 t v 208'),
            (b'procFilesBoot', b'store64 t v 208', b'store64 t v 200'),
            (b'procFilesBoot', b'store64 t v 216', b'store64 t v 208'),
            (b'procFilesTag', b'load64 t 176', b'load64 t 168'),
            (b'procFilesTag', b'load64 t 208', b'load64 t 200'),
            (b'procFilesTag', b'return 0x80000102', b'return 0x80000101'),
        ))

    def test_dispatch(self):
        baseline = self._valid_frame('ProcFile')
        source = self.cwd / 'ProcFile.form'
        original = source.read_bytes()
        for old, new in (
            (b'tag >= 0x80000100', b'tag >= 0x80000101'),
            (b'procFilesRead h tag', b'procFilesRead h node'),
        ):
            with self.subTest(change=old):
                self.assertEqual(original.count(old), 1)
                source.write_bytes(original.replace(old, new))
                self._assert_repinned_rejected(baseline, b'ArchFlow_procRenderNode')

        # Change the lookup and its plan together. The independent tag law
        # must still require the live node, not the null sentinel.
        plan = self.cwd / 'ProcFileFlow.form'
        flow = plan.read_bytes()
        self.assertEqual(original.count(b'procFilesTag node'), 1)
        self.assertEqual(flow.count(b'files node (fun'), 1)
        source.write_bytes(original.replace(b'procFilesTag node', b'procFilesTag 0'))
        plan.write_bytes(flow.replace(b'files node (fun', b'files z (fun'))
        self._assert_repinned_rejected(baseline, b'CPTagChecked')


if __name__ == '__main__':
    unittest.main()
