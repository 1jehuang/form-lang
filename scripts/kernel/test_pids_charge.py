"""Host-only re-pinned Form regressions for hierarchical PID charging."""
import tempfile
import unittest
from pathlib import Path

import test_machine


class PidsCharge(unittest.TestCase):
    _valid_frame = test_machine.FormArchitecture._valid_frame
    _assert_repinned_rejected = test_machine.FormArchitecture._assert_repinned_rejected

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def check_cases(self, module, cases):
        baseline = self._valid_frame(module)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / (module + '.form')
        original = source.read_text()
        pins = profile.read_bytes()
        for declaration, old, new, *paired in cases:
            with self.subTest(declaration=declaration, replacement=new):
                profile.write_bytes(pins)
                self.assertEqual(original.count(old), 1)
                source.write_text(original.replace(old, new))
                if paired:
                    plan = self.cwd / 'CloneFlow.form'
                    healthy = plan.read_text()
                    before, after = paired
                    self.assertEqual(healthy.count(before), 1)
                    plan.write_text(healthy.replace(before, after))
                try:
                    self._assert_repinned_rejected(baseline, declaration.encode())
                finally:
                    if paired:
                        plan.write_text(healthy)

    def test_clone(self):
        guard = 'x = call cgGuard leader place'
        wrong = 'x = call cgGuard leader leader'
        self.check_cases('Clone', [
            ('ArchFlow_cloneCall_reserve', guard + '\nif x == 0 goto again\nchild = call taskSpare',
             'child = call taskSpare\n' + guard + '\nif x == 0 goto again'),
            ('ArchFlow_cloneCall_reserve', guard, wrong),
            ('pidsBeforeReserve', guard, wrong,
             'admit leader place (fun (answer', 'admit leader leader (fun (answer'),
        ])

    def test_group_task(self):
        self.check_cases('GroupTask', [
            ('ArchFlow_cgGuard', 'key = place - 1', 'key = place - 0'),
            ('ArchFlow_cgGuard_walk', 'row = load64 meta\ndepth', 'row = load64 meta 8\ndepth'),
            ('ArchFlow_cgGuard_walk', 'if n >= cap goto no', 'if n > cap goto no'),
            ('ArchFlow_cgCount_scan', 'if g == 0 goto next\nif key == 0 goto hit',
             'if g != t goto next\nif key == 0 goto hit'),
            ('ArchFlow_cgCount_scan', 'x = call nsInside p q', 'x = call nsInside q p'),
        ])

    def test_group_pid(self):
        self.check_cases('GroupPid', [
            ('ArchFlow_cgSet', 'if tag != 29 goto bad', 'if tag != 28 goto bad'),
            ('ArchFlow_cgSet_digit', 'if value > 4194304 goto bad', 'if value > 4194305 goto bad'),
            ('ArchFlow_cgSet', 'store64 p value 16', 'store64 p value 8'),
        ])
