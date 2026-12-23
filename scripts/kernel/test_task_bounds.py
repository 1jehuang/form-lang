"""Run after the normal kernel build. The probe is untrusted user code."""
import unittest

import test_machine


class TaskBounds(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def mutate(self, module, old, new):
        source = self.cwd / (module + '.form')
        text = source.read_text()
        self.assertEqual(text.count(old), 1)
        source.write_text(text.replace(old, new))

    def test_reservation(self):
        for declaration, old, new in (
            ('taskSpare', 'if n > 64', 'if n > 65'),
            ('taskSpare', 'i = 1\nscan:', 'i = 0\nscan:'),
            ('taskSpare_scan', 'if i >= n', 'if i > n'),
            ('taskSpare_scan', 'if state == 0', 'if state == 4'),
            ('cloneCall', 'if policy == clonePthread', 'if policy == cloneVfork'),
            ('cloneCall_reserve', 'if child == 0 goto again', 'if child == 0 goto nomem'),
            ('cloneCall_reserve', 'if root == old goto nomem', ''),
            ('cloneCall_reserve', 'if root == 0 goto nomem', ''),
            ('cloneCall_reserve', 'call spaceDrop root\ngoto again', 'goto again'),
            ('cloneCall_reserve', 'call spaceDrop root\ngoto fault', 'goto fault'),
            ('cloneCall_publish', 'store64 child 1\n', 'store64 child 0\n'),
        ):
            with self.subTest(change=old):
                baseline = self._valid_frame('Clone')
                self.mutate('Clone', old, new)
                self._assert_repinned_rejected(baseline, b'ArchFlow_' + declaration.encode())

    def test_matched_bad_plans(self):
        for law, code, bad, plan, changed in (
            (b'BoundEntry', 'if n > 64', 'if n > 65', 'lt (lit 0x40) n', 'lt (lit 0x41) n'),
            (b'BoundStep', 'if state == 0', 'if state == 4', 'eq state (lit 0x0)', 'eq state (lit 0x4)'),
            (b'BoundFork', 'if root == old goto nomem', '', 'eq root old deny publish', 'publish'),
        ):
            with self.subTest(law=law):
                baseline = self._valid_frame('Clone')
                self.mutate('Clone', code, bad)
                self.mutate('CloneFlow', plan, changed)
                self._assert_repinned_rejected(baseline, law)

    def test_guest(self):
        runner = test_machine.FormDirect()
        for n, args in [('1', ()), ('2', ('two',))]:
            with self.subTest(tasks=n):
                runner.guest('--tasks', n, '--file', '/probe', runner.artifacts / 'TaskBoundProbe',
                             '--', '/probe', *args)


if __name__ == '__main__':
    unittest.main()
