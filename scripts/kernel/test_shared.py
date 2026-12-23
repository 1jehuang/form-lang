"""Shared PTE publication is guarded even if the operation and its plan agree."""
import unittest

import test_machine


class Shared(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_guards(self):
        # Replace source and CPS together, then recompute the import digest.
        # Require the independent law (not syntax or module linkage) to fail.
        cases = (
            ('Extent', 'if phys < 0x400000', 'if phys < 0x300000',
             'lt phys (lit 0x400000)', 'lt phys (lit 0x300000)'),
            ('Extent', 't = limit - phys', 't = limit + phys',
             'sat limit phys', 'plus limit phys'),
            ('Extent', 't = policy & 2', 't = policy & 1',
             'eq (band policy (lit 0x2))', 'eq (band policy (lit 0x1))'),
            ('Stage', 'replace = policy & 1', 'replace = policy & 2',
             'cvmDemand start n perms (band policy (lit 0x1))',
             'cvmDemand start n perms (band policy (lit 0x2))'),
            ('Stage', 'tag = tag << 54', 'tag = tag << 53',
             'shl (band policy (lit 0x2)) (lit 0x36)', 'shl (band policy (lit 0x2)) (lit 0x35)'),
            ('Stage', 'shMark phys n owner\nif rc', 'shMark phys n data\nif rc',
             'cshMark (sat data (lit 0xffff800000000000)) n owner',
             'cshMark (sat data (lit 0xffff800000000000)) n data'),
            ('Publish', 'call shareRef bits 1', 'call shareRef bits 0',
             'cshareRef (bor bits16 tag) (lit 0x1)', 'cshareRef (bor bits16 tag) (lit 0x0)'),
            ('Publish', 'store64 slot bits', 'store64 slot tag',
             'write64 slot15 (lit 0x0) (bor bits16 tag)', 'write64 slot15 (lit 0x0) tag'),
            ('Publish', 'va = va + 4096', 'va = va + 8192',
             'plus va (lit 0x1000)', 'plus va (lit 0x2000)'),
        )
        for target, code, bad, plan, wrong in cases:
            with self.subTest(corruption=bad):
                baseline = self._valid_frame('Shared')
                for name, old, new in [('Shared', code, bad), ('SharedFlow', plan, wrong)]:
                    path = self.cwd / (name + '.form')
                    text = path.read_text()
                    self.assertIn(old, text)
                    path.write_text(text.replace(old, new))
                self._assert_repinned_rejected(baseline, ('Shared' + target + 'Checked').encode())


if __name__ == '__main__':
    unittest.main()
