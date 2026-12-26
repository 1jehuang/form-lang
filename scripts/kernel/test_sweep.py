"""Check sweep obligations directly against single semantic mutations."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
ACCESS = KERNEL / 'access'


class SweepLaws(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        inputs = (ACCESS / 'inputs.sha256').read_text().splitlines()
        for source in [*(ROOT / 'FormLang').glob('*.form'),
                       *(ROOT / line.split()[1] for line in inputs),
                       *ACCESS.glob('*.form')]:
            shutil.copyfile(source, self.work / source.name)

    def law(self, root, declaration, old, new, target='ScheduleFlow'):
        def check():
            return subprocess.run([ROOT / 'form', '--check', root + '.form'], cwd=self.work,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, timeout=60)

        path = self.work / (target + '.form')
        source = path.read_bytes()
        self.assertEqual(source.count(old.encode()), 1, (target, old))
        self.assertNotEqual(old, new)
        clean = check()
        self.assertEqual(clean.returncode, 0, clean.stdout)
        try:
            path.write_bytes(source.replace(old.encode(), new.encode()))
            mutant = check()
            self.assertGreater(mutant.returncode, 0, mutant.stdout)
            self.assertIn(f'declaration {declaration} failed type checking', mutant.stdout)
            self.assertNotRegex(mutant.stdout.lower(), r'budget exceeded|exhausted|out of fuel')
        finally:
            path.write_bytes(source)
            restored = check()
            self.assertEqual(restored.returncode, 0, restored.stdout)

    def test_map_slot(self):
        self.law('CursorSlot', 'caCurrent', 'read64 table (lit 0x8) (fun (thread : V)',
                 'read64 table (lit 0x10) (fun (thread : V)', 'TaskFlow')

    def test_stride(self):
        code = 'lt index (lit 0x100)\n    (read64 table (lit 0x0) (fun (base : V) => ret (plus (mul index (lit 0x2000)'
        self.law('CursorSlot', 'TaskStrideChecked', code, code.replace('0x2000', '0x1000'), 'TaskFlow')

    def test_offset(self):
        self.law('CursorOffset', 'coCore', ' b) b) d) j :=\n  coBack',
                 ' b) b) d) (succ j) :=\n  coBack', 'CursorOffset')

    def test_current_store(self):
        self.law('CursorRecord', 'crCurrent', 'store tasks (lit 0x8) thread',
                 'store tasks (lit 0x9) thread')

    def test_current_width(self):
        self.law('CursorRecord', 'crCurrent', 'store tasks (lit 0x8) thread',
                 'write8 tasks (lit 0x8) thread')

    def test_unpaired_handoff(self):
        self.law('CursorHandoff', 'chBranch', '(ret i))', '(ret arena))', 'HandoffFlow')

    def test_restore_update(self):
        self.law('CursorNext', 'cnSet', '=> change t f old', '=> change f t old', 'SweepRules')

    def test_restart_source(self):
        self.law('CursorWalk', 'cnStage', '(f j old : Nat) => j',
                 '(f j old : Nat) => f', 'CursorNext')

    def test_visit_pointer(self):
        self.law('CursorVisit', 'cpPoints', 'SqPoints x (at x)', 'SqPoints x (at (succ x))',
                 'CursorVisit')

    def test_feedback(self):
        self.law('CursorWalk', 'cnStage', '(v : Nat) => entry)',
                 '(v : Nat) (old : Nat) => succ (entry old))', 'CursorNext')

    def test_incoming(self):
        self.law('CursorStep', 'cvStep', '(after : Eq Nat next (sqTurns',
                 '(after : Eq Nat (succ next) (sqTurns', 'CursorStep')

    def test_nonempty(self):
        self.law('CursorWitness', 'cwTailGood', 'cwReply : SqReply := sqSampleReply',
                 'cwReply (i : Nat) (a : SqAsk) : Nat := pick Nat (beq i five) one zero', 'CursorWitness')

    def test_full_rotation(self):
        # Dropping the rest of the series must break the symbolic length
        # proof. Reducing a concrete 255-step counterexample would check
        # the evaluator's fuel instead of the modeled service boundary.
        self.law('CursorExample', 'cwLength', 'cwReply avEmpty k)',
                 'cwReply avEmpty cvEnd)', 'CursorWitness')

    def test_activation_bound(self):
        self.law('CursorService', 'cvPassBound', 'Le sqcN (cvCount k)',
                 'Le (alLit 0xff) (cvCount k)', 'CursorService')

    def test_interrupt(self):
        self.law('SweepEntry', 'sqEntryRetires', 'retire (lit 0xb) (lit 0x1)',
                 'save (lit 0xb) (lit 0x1)')

    def test_current_slot(self):
        self.law('SweepEntry', 'sqEntryLog', 'quot (sat thread base) (lit 0x2000)',
                 'quot (sat base thread) (lit 0x2000)')

    def test_restore_recipient(self):
        self.law('SweepServe', 'sqCanServe', 'SqServed thread (sqVisit slot t',
                 'SqServed leader (sqVisit slot t', 'SweepServe')

    def test_continuity(self):
        self.law('SweepCircle', 'sqJoinAim', '(r : SqAim x (sqTurns j a) b P)',
                 '(r : SqAim x j b P)', 'SweepCircle')

    def test_link(self):
        self.law('SweepSeries', 'sqWindowStep', 'p (sqTurns j (sqVisits r)) q',
                 'p j q', 'SweepSeries')

    def test_progress(self):
        self.law('SweepLimit', 'sqProgress', '=> Nat) zero', '=> Nat) one', 'SweepLimit')

    def test_service_threshold(self):
        self.law('SweepLimit', 'sqPassBound', 'Le sqcN (sqPasses series)',
                 'Le (alLit 0xff) (sqPasses series)', 'SweepLimit')

    def test_mask(self):
        self.law('SweepMask', 'sqMod', '(alLit 0xff)', '(alLit 0xfe)', 'SweepMask')

    def test_live_mask(self):
        self.law('SweepTimeout', 'sqfExpired', 'band (plus previous run) (lit 0xff)',
                 'band (plus previous run) (lit 0x7f)')

    def test_countdown(self):
        self.law('SweepSkip', 'sqLast', 'sat remaining (lit 0x1)', 'sat remaining (lit 0x0)')

    def test_restore_reply(self):
        self.law('SweepSample', 'sqServedExample', 'give zero sqSampleInside',
                 'give one sqSampleInside', 'SweepSample')

    def test_slot(self):
        self.law('SweepTimeout', 'sqfExpired', 'slot index (fun (thread : V)',
                 'slot previous (fun (thread : V)')

    def test_threshold(self):
        self.law('SweepSkip', 'sqLast', 'eq left (lit 0x0)', 'eq left (lit 0x1)')

    def test_alarm(self):
        self.law('SweepPass', 'sqHeaderOK', 'poll now (fun (a : V)', 'poll index (fun (a : V)')

    def test_timeout(self):
        self.law('SweepTimeout', 'sqfExpired', 'wrap z (lit 0x6e)', 'wrap z (lit 0x6d)')

    def test_stopped(self):
        self.law('SweepGuard', 'sqGuardBorrow', 'eq stopped z', 'eq z z')

    def test_borrower(self):
        self.law('SweepGuard', 'sqGuardBorrow', 'eq borrower z', 'eq z z')

    def test_retired(self):
        self.law('SweepRetry', 'sqrProjection', 'eq s (lit 0x4) sweep', 'eq s (lit 0x4) skip')

    def test_idle_order(self):
        self.law('SweepSkip', 'sqLast', 'idle (fun (a : V) => budget',
                 'budget (fun (a : V) => idle')

    def test_visit_count(self):
        self.law('SweepCount', 'sqBound', 'sqCount succ sqKeep sqKeep',
                 'sqCount succ succ sqKeep', 'SweepCount')

    def test_ordinal(self):
        self.law('SweepOrder', 'sqAtOrder', 'Nat) j (fun (m x : Nat) => h m d)',
                 'Nat) (succ j) (fun (m x : Nat) => h m d)', 'SweepOrder')


if __name__ == '__main__':
    unittest.main()
