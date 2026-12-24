"""Offline Form checks. No firmware, device, emulator or SDK required."""

from itertools import product
import os
from pathlib import Path
import tempfile
import unittest

import image


def access(grant, phase):
    rule = 'rescue' if phase == 'down' else 'app'
    return f'(Access_{rule} {grant} {phase} yes)'


class RecoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        image.stage_checker(cls.work)
        cls.model = (image.HERE / 'Recovery.form').read_text()

    def check(self, claims):
        source = self.work / 'Trial.form'
        source.write_text(self.model + '\n' + claims + '\n')
        return image.command(self.work / 'form', '--check', source)

    def test_every_start_and_grant_pair(self):
        # Ask Form to check either a witness or a refutation of the exact
        # endpoint for each case. Never treat a checker error as a refutation.
        phases = ('down', 'live', 'matched', 'stock')
        claims = {}
        counts = []
        for left, right in product(('Never', 'Yes'), repeat=2):
            successes = 0
            for a, b in product(phases, repeat=2):
                start = f'{left} {right} {a} {b}'
                name = 'trial_' + start.replace(' ', '_')
                goal = f'Run {start} stock stock'
                if left == 'Never' and a == 'down':
                    claims[name] = f'(p : {goal}) : Never := leftRequired Never {right} {b} stock stock p yes'
                elif right == 'Never' and b == 'down':
                    claims[name] = f'(p : {goal}) : Never := rightRequired {left} Never {a} stock stock p yes'
                else:
                    claims[name] = f': {goal} := restore {start} {access(left, a)} {access(right, b)}'
                    successes += 1
            counts.append(successes)
        log = self.check('\n'.join(f'theorem {name} {term}' for name, term in claims.items()))
        self.assertEqual(counts, [9, 12, 12, 16])
        self.assertEqual(len(claims), 64)
        for name in (*claims, 'independent', 'pairReport', 'normalReturn', 'lateFailure', 'noAppRecovery'):
            self.assertEqual(log.count(f'checked {name} by term'), 1, name)

    def test_interrupted_arm_alone_with_unchanged_peer(self):
        # Lose the target after a matching report. The peer has no rescue
        # grant and may itself be down. Its exact phase must be preserved.
        log = self.check('''
theorem retryLeft (s : Phase) : Run Yes Never matched s stock s :=
  finishLeft Yes Never matched s down s
    (Run_faultL Yes Never matched s matched s (Run_start Yes Never matched s))
    (Access_rescue Yes down yes)
theorem retryRight (s : Phase) : Run Never Yes s matched s stock :=
  finishRight Never Yes s matched s down
    (Run_faultR Never Yes s matched s matched (Run_start Never Yes s matched))
    (Access_rescue Yes down yes)
''')
        self.assertIn('checked retryLeft by term', log)
        self.assertIn('checked retryRight by term', log)

    def test_peer_grant_cannot_rescue_target(self):
        for grants, rule, end in [('Never Yes', 'finishLeft', 'stock down'),
                                  ('Yes Never', 'finishRight', 'down stock')]:
            with self.subTest(rule=rule), self.assertRaisesRegex(ValueError, 'wrongSide failed type checking'):
                self.check(f'theorem wrongSide : Run {grants} down down {end} := '
                           f'{rule} {grants} down down down down (Run_start {grants} down down) '
                           '(Access_rescue Yes down yes)')

    def test_report_and_one_cold_check_are_not_enough(self):
        for term in ('pairReport', 'Run_coldL Never Never live live matched pairReport',
                     'Run_coldR Never Never live live matched pairReport'):
            with self.subTest(term=term), self.assertRaisesRegex(ValueError, 'premature failed type checking'):
                self.check(f'theorem premature : Run Never Never live live stock stock := {term}')

    def test_paired_update_needs_both_apps(self):
        for start in ('live down', 'down live'):
            with self.subTest(start=start), self.assertRaisesRegex(ValueError, 'missingArm failed type checking'):
                self.check(f'theorem missingArm : Run Never Never {start} matched matched := '
                           f'Run_pair Never Never {start} {start} (Run_start Never Never {start}) yes yes')


if __name__ == '__main__':
    unittest.main()
