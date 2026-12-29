"""Run after the normal kernel build. The probe is untrusted user code."""
import unittest

import test_machine


class TaskBounds(unittest.TestCase):
    # Cache only complete successful frames keyed by every input (see _valid_frame).
    healthy_outputs = {}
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
            ('taskSpare', 'if n > 256', 'if n > 257'),
            ('taskSpare', 'i = 1\nscan:', 'i = 0\nscan:'),
            ('taskSpare_scan', 'if i >= n', 'if i > n'),
            ('taskSpare_scan', 'if state == 0', 'if state == 4'),
            ('taskSpare_scan', 'old = load64 p 24', 'old = 0'),
            ('taskSpare_scan', 'if i <= old goto present', 'if i >= old goto present'),
            ('taskSpare_scan', 'store64 p i 24', 'store64 p i 16'),
            ('taskSpare_scan', 'store64 p i 24\npresent:', 'present:'),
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
        import re
        import subprocess

        for law, code, bad, plan, changed in (
            (b'BoundEntry', 'if n > 256', 'if n > 257', 'lt (lit 0x100) n', 'lt (lit 0x101) n'),
            (b'BoundStep', 'if state == 0', 'if state == 4', 'eq state (lit 0x0)', 'eq state (lit 0x4)'),
            (b'BoundFork', 'if root == old goto nomem', '', 'eq root old deny publish', 'publish'),
            (b'taskPeakChecked', 'store64 p i 24', 'store64 p i 16',
             'store table (lit 0x18) i (ret t)', 'store table (lit 0x10) i (ret t)'),
        ):
            with self.subTest(law=law):
                # TaskBounds belongs to GroupTask. The peak law lives with
                # the shared scan and is required directly by Clone.
                owner, peer = ('Clone', 'GroupTask') if law == b'taskPeakChecked' else ('GroupTask', 'Clone')
                baseline = self._valid_frame(owner)
                self.mutate('Clone', code, bad)
                self.mutate('TaskReserve', plan, changed)
                if law == b'BoundStep':
                    # Match the earlier peak observer to this mutant only.
                    # Leave the independent vacancy criterion in LBS intact.
                    reserve = self.cwd / 'TaskReserve.form'
                    text = reserve.read_text()
                    self.assertEqual(text.count('eq v (lit 0x0) y z'), 2)
                    reserve.write_text(text.replace('eq v (lit 0x0) y z', 'eq v (lit 0x4) y z'))
                    self.mutate('TaskReserve', 'eq v z (read64 table', 'eq v (lit 0x4) (read64 table')

                # Both roots import TaskReserve. Refresh only the peer's
                # source closure here; the existing helper handles the owner,
                # checks the exact law failure and preserves its good frame.
                stale = subprocess.run([test_machine.machine.ROOT / 'form', '--check', peer + '.form'],
                                       cwd=self.cwd, capture_output=True, timeout=1200)
                self.assertEqual(stale.returncode, 1, stale.stderr)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                profile = self.cwd / 'Architecture.form'
                original = profile.read_bytes()
                prefix = b'module ' + peer.encode() + b' '
                updated, count = re.subn(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$', prefix + digest[1], original)
                self.assertEqual(count, 1)
                self.assertNotEqual(updated, original)
                profile.write_bytes(updated)
                self._assert_repinned_rejected(baseline, law)

    def test_repinned_banks(self):
        # A self-consistent but short table, wrong physical stride or a
        # signal bank indexed by the task limit must not be admissible.
        for module, law, before, after, old, new in (
            ('Task', b'TaskBackingChecked', 'kAlloc 2097152', 'kAlloc 524288',
             'alloc (lit 0x200000) (fun (first', 'alloc (lit 0x80000) (fun (first'),
            ('Task', b'TaskBackingChecked', 'store64 p t 8\nstore64 p 1 16',
             'store64 p t 8\nstore64 p 0 16',
             'store table (lit 0x10) one thread', 'store table (lit 0x10) z thread'),
            ('Task', b'TaskStrideChecked', 't = i * TASK_SIZE', 't = i * 4096',
             'lt index (lit 0x100)\n    (read64 table (lit 0x0) (fun (base : V) => ret (plus (mul index (lit 0x2000)',
             'lt index (lit 0x100)\n    (read64 table (lit 0x0) (fun (base : V) => ret (plus (mul index (lit 0x1000)'),
            ('Pending', b'PendingSlotChecked', 'slot = slot / 8192', 'slot = slot / 4096',
             'quot (sat t first) (lit 0x2000)', 'quot (sat t first) (lit 0x1000)'),
            ('Pending', b'PendingSlotChecked', 'slot = slot * 64', 'slot = slot * 256',
             'plus (mul bank (lit 0x40)) sig', 'plus (mul bank (lit 0x100)) sig'),
            ('Pending', b'PendingSlotChecked', 'slot = slot * 24', 'slot = slot * 16',
             'sat ordinal (lit 0x1)) (lit 0x18)', 'sat ordinal (lit 0x1)) (lit 0x10)'),
        ):
            with self.subTest(change=after):
                baseline = self._valid_frame(module)
                self.mutate(module, before, after)
                self.mutate(module + 'Flow', old, new)
                self._assert_repinned_rejected(baseline, law)

    def test_guest(self):
        runner = test_machine.FormDirect()
        for n, args in [('1', ()), ('2', ('two',))]:
            with self.subTest(tasks=n):
                runner.guest('--tasks', n, '--file', '/probe', runner.artifacts / 'TaskBoundProbe',
                             '--', '/probe', *args)


if __name__ == '__main__':
    unittest.main()
