"""A numeric descriptor alone must not authorize a submission."""
import unittest
import test_machine


class RingDispatch(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_repinned(self):
        cases = (
            ('t != 426 goto unsupported', 't != 425 goto unsupported',
             'eq nr (lit 0x1aa)', 'eq nr (lit 0x1a9)'),
            ('t = load64 d 24\nif t != 19 goto wrong', 't = load64 d 24\nif t != 16 goto wrong',
             'eq kind (lit 0x13)', 'eq kind (lit 0x10)'),
            ('d = load64 d 8', 'd = load64 d 16',
             'read64 d (lit 0x8)', 'read64 d (lit 0x10)'),
            ('t != 1 goto bad', 't != 0 goto bad',
             'eq active (lit 0x1)', 'eq active (lit 0x0)'),
            ('call ringEnter frame d', 'call ringEnter frame frame',
             'ringEnter frame h ret', 'ringEnter frame frame ret'),
        )
        baseline = self._valid_frame('Ring')
        for src, mutation, flow, paired in cases:
            with self.subTest(change=src):
                originals = {}
                try:
                    for name, old, new in [('Ring.form', src, mutation),
                                           ('RingDispatch.form', flow, paired)]:
                        path = self.cwd / name
                        originals[path] = path.read_text()
                        self.assertEqual(originals[path].count(old), 1)
                        path.write_text(originals[path].replace(old, new))
                    profile = self.cwd / 'Architecture.form'
                    originals[profile] = profile.read_text()
                    self._assert_repinned_rejected(baseline, b'RingGuarded')
                finally:
                    for path, data in originals.items():
                        path.write_text(data)


if __name__ == '__main__':
    unittest.main()
