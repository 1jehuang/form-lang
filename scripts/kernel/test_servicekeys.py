"""An admitted tag does not authorize swapping syscall numbers or callees."""
import unittest
import test_machine


class ServiceKeys(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_repinned_route(self):
        baseline = self._valid_frame('Linux')
        for filename, old, new in (
                ('Linux.form', 'serviceCall frame n', 'serviceCall frame frame'),
                ('LinuxFlow.form', 'dispatchService frame number done',
                 'dispatchService frame frame done')):
            path = self.cwd / filename
            text = path.read_text()
            self.assertEqual(text.count(old), 1)
            path.write_text(text.replace(old, new))
        self._assert_repinned_rejected(baseline, b'serviceRoute')

    def test_repinned(self):
        # Change both the Sys procedure and the exact flow. The independent
        # authorization proof must still reject the now-matching pair.
        cases = (
            ('serviceCases', 'if n == 317 goto guardCall', 'if n == 318 goto guardCall',
             'pick 0x13d guardCall', 'pick 0x13e guardCall'),
            ('serviceCases', 'if n == 457 goto mountCall', 'if n == 457 goto treeCall',
             'pick 0x1c9 mountCall', 'pick 0x1c9 treeCall'),
            ('serviceCases', 'if n == 467 goto treeCall', 'if n == 467 goto mountCall',
             'pick 0x1d3 treeCall', 'pick 0x1d3 mountCall'),
            ('serviceCases', 'if n == 440 goto rangeHintsCall', 'if n == 440 goto clockEvent',
             'pick 0x1b8 rangeHintsCall', 'pick 0x1b8 clockEvent'),
            ('serviceCases', 'if n == 244 goto mqCall', 'if n == 244 goto clockEvent',
             'pick 0xf4 mqCall', 'pick 0xf4 clockEvent'),
            ('serviceCases', 'if n == 469 goto attrCall', 'if n == 469 goto clockEvent',
             'pick 0x1d5 attrCall', 'pick 0x1d5 clockEvent'),
            ('serviceCases', 'if n == 312 goto compareCall', 'if n == 313 goto compareCall',
             'pick 0x138 compareCall', 'pick 0x139 compareCall'),
            ('serviceCases', 'if n == 303 goto fileHandleCall', 'if n == 303 goto clockEvent',
             'pick 0x12f fileHandleCall', 'pick 0x12f clockEvent'),
            ('serviceCases', 'if n == 279 goto numaCall', 'if n == 279 goto clockEvent',
             'pick 0x117 numaCall', 'pick 0x117 clockEvent'),
            ('serviceCases', 'if n == 426 goto ringCall', 'if n == 426 goto pdCall',
             'pick 0x1aa ringCall', 'pick 0x1aa pdCall'),
            ('serviceCases', 'if n == 289 goto sdCall', 'if n == 288 goto sdCall',
             'pick 0x121 sdCall', 'pick 0x120 sdCall'),
            ('serviceCases', 'if n == 424 goto pdCall', 'if n == 424 goto semCall',
             'pick 0x1a8 pdCall', 'pick 0x1a8 semCall'),
            ('serviceGuarded', 'result = call semCall frame', 'result = call semCall n',
             '(delegate semCall)', '(semCall number done)'),
            ('serviceGuarded', 'unsupported:\nresult = 0 -% 38',
             'unsupported:\nresult = 0 -% 22',
             '(delegate rseqCall) (fail (lit 0x26))', '(delegate rseqCall) (fail (lit 0x16))'),
        )
        baseline = self._valid_frame('Services')
        for decl, src, mutated, plan, changed in cases:
            with self.subTest(change=src):
                originals = {}
                try:
                    for filename, old, new in [('Services.form', src, mutated),
                                               ('ServiceFlow.form', plan, changed)]:
                        path = self.cwd / filename
                        originals[path] = path.read_text()
                        self.assertEqual(originals[path].count(old), 1)
                        path.write_text(originals[path].replace(old, new))
                    profile = self.cwd / 'Architecture.form'
                    originals[profile] = profile.read_text()
                    self._assert_repinned_rejected(baseline, decl.encode())
                finally:
                    for path, data in originals.items():
                        path.write_text(data)


if __name__ == '__main__':
    unittest.main()
