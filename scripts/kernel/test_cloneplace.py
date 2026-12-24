"""Coordinated clone3 placement and pidfd route changes must fail the laws."""
import unittest

import test_machine


class ClonePlacement(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def challenge(self, module, cases):
        # A baseline frame is immutable across the whole run. Each rejected
        # change must leave the previous bytes intact even after re-pinning.
        baseline = self._valid_frame(module)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / (module + '.form')
        plan = self.cwd / (module + 'Flow.form')
        original = {f: f.read_text() for f in (profile, source, plan)}
        for law, code, mutant, before, after in cases:
            with self.subTest(law=law, change=mutant):
                try:
                    for f, a, b in ((source, code, mutant), (plan, before, after)):
                        self.assertEqual(original[f].count(a), 1, a)
                        f.write_text(original[f].replace(a, b))
                    self._assert_repinned_rejected(baseline, law.encode())
                finally:
                    for path, text in original.items():
                        path.write_text(text)

    def test_repinned_placement(self):
        self.challenge('Clone', [
            ('cgDestination', 'x = flags & 0x200000000\nif x == 0 goto ordinary',
             'x = flags & 0x100000000\nif x == 0 goto ordinary',
             '0x200000000)) z (ret z)', '0x100000000)) z (ret z)'),
            ('cgDestination', 'if size < 88 goto invalid', 'if size < 80 goto invalid',
             'lt size (lit 0x58) deny', 'lt size (lit 0x50) deny'),
            ('cgDestination', 'x = flags & 0x10000\nif x != 0 goto invalid',
             'x = flags & 0x20000\nif x != 0 goto invalid',
             'eq (band flags (lit 0x10000)) z\n        (read args',
             'eq (band flags (lit 0x20000)) z\n        (read args'),
            ('cgDestination', 'fd = load64 args 80', 'fd = load64 args 72',
             'read args (lit 0x50) (fun', 'read args (lit 0x48) (fun'),
            ('cgDestination', 'key = call cgTarget fd', 'key = call cgTarget args',
             'target fd (fun (key : V)', 'target args (fun (key : V)'),
            ('cgDestination', 'if key >= 0xffffffffffffefff', 'if key >= 0x800000000000',
             'lt key (lit 0xffffffffffffefff)', 'lt key (lit 0x800000000000)'),
            ('cgDestination', 'key = key + 1', 'key = key + 2',
             '(plus key (lit 0x1))) (ret key)', '(plus key (lit 0x2))) (ret key)'),
            ('cgConsume', 'if place <= 0xffffffffffffefff', 'if place <= 0x800000000000',
             'lt (lit 0xffffffffffffefff) place', 'lt (lit 0x800000000000) place'),
            ('cgConsume', 'flags = flags & 0xfffffffdffffffff', 'flags = flags & 0xffffffff',
             'read args (lit 0x20) (fields place (band raw (lit 0xfffffffdffffffff)',
             'read args (lit 0x20) (fields place (band raw (lit 0xffffffff)'),
            ('checkedSealGroup', 'if place == 0 goto inherited', 'if place == 1 goto inherited',
             'eq place z fresh', 'eq place (lit 0x1) fresh'),
            ('checkedSealGroup', 'x = place - 1', 'x = place - 2',
             '(sat place (lit 0x1)) fresh', '(sat place (lit 0x2)) fresh'),
            ('checkedSealGroup', 'store64 child x 1496', 'store64 child x 1504',
             'fieldAt (lit 0x5d8)', 'fieldAt (lit 0x5e0)'),
        ])

    def test_repinned_pidfd(self):
        self.challenge('Fd', [
            ('pdDispatchChecked', 'if kind == 13 goto processControl',
             'if kind == 12 goto processControl',
             'eq kind (lit 0xd) (pdInfo', 'eq kind (lit 0xc) (pdInfo'),
            ('pdDispatchChecked', 'call pdInfo desc b c', 'call pdInfo desc b b',
             'pdInfo desc cmd c ret', 'pdInfo desc cmd cmd ret'),
        ])
