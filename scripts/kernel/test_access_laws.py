"""Exercise independent access laws directly, bypassing publisher hash checks."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
ACCESS = KERNEL / 'access'


class AccessLaws(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        inputs = (ACCESS / 'inputs.sha256').read_text().splitlines()
        for source in [*(ROOT / 'FormLang').glob('*.form'),
                       *(ROOT / line.split()[1] for line in inputs),
                       *ACCESS.glob('*.form')]:
            shutil.copyfile(source, self.work / source.name)

    def check_law(self, root, declaration, *changes):
        def check():
            return subprocess.run([ROOT / 'form', '--check', root + '.form'], cwd=self.work,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, timeout=60)

        clean = check()
        self.assertEqual(clean.returncode, 0, clean.stdout)
        for name, old, new in changes:
            path = self.work / (name + '.form')
            source = path.read_text()
            # The CPS selector is repeated in its local witnesses. Move those
            # together to reach the independent law, not a stale intermediate.
            self.assertIn(old, source)
            if not name.endswith('Flow'):
                self.assertEqual(source.count(old), 1, (name, old))
            path.write_text(source.replace(old, new))
        mutant = check()
        self.assertGreater(mutant.returncode, 0, mutant.stdout)
        self.assertIn(f'declaration {declaration} failed type checking', mutant.stdout)

    def test_floor(self):
        self.check_law('AccessShape', 'ahShape',
                       ('Pages', 'local room limit\nif va < 0x400000 goto bad', 'local room limit\nif va < 0x200000 goto bad'),
                       ('FaultFlow', '(va count : V) : R :=\n  lt va (lit 0x400000)', '(va count : V) : R :=\n  lt va (lit 0x200000)'))

    def test_descent(self):
        self.check_law('AccessWalk', 'awStep',
                       ('Pages', 'shift = shift - 9', 'shift = shift - 8'),
                       ('WalkFlow', 'sat shift (lit 0x9)', 'sat shift (lit 0x8)'))

    def test_pool_link(self):
        self.check_law('AccessPool', 'akEffects',
                       ('Pages', 'store64 head link', 'store64 head frame'),
                       ('FaultFlow', 'write64 pgPool (lit 0x0) link', 'write64 pgPool (lit 0x0) frame'))

    def test_fill_destination(self):
        self.check_law('AccessDemand', 'afDestination',
                       ('Pages', 'store64 slot bits\ncall kInvalidate va\nreturn 1',
                        'store64 va bits\ncall kInvalidate va\nreturn 1'),
                       ('DemandFlow', 'store dst (lit 0x0)', 'store va (lit 0x0)'))

    def test_byte_store(self):
        self.check_law('AccessBytes', 'bfLast',
                       ('AccessBytes', 'srStore m (add b d) eight v q', 'srStore m (add b d) seven v q'))

    def test_byte_tail(self):
        self.check_law('AccessByteSpan', 'bdTail',
                       ('AccessByteSpan', 'srLoad (srStore m a (succ n) v) (succ a) n',
                        'srLoad (srStore m a (succ n) v) a n'))

    def test_entry_high_digit(self):
        self.check_law('AccessEntryBound', 'bqProof1',
                       ('AccessEntryBound', 'bqInv (bqAt bqK2 perms)', 'bqInv (bqAt bqK1 perms)'),
                       ('AccessEntryBound', 'bqFlip (bqAt bqK2 perms)', 'bqFlip (bqAt bqK1 perms)'))

    def test_text_bypass(self):
        self.check_law('AccessText', 'xtCheck',
                       ('Supervisor', 'ok = call userOk source chunk 0\nif ok == 0 goto failed',
                        'ok = call userOk source chunk 0\nif ok != 0 goto failed'),
                       ('AdapterFlow', 'eq ok z (ret z) (copy src dst cap used size)',
                        'eq ok z (copy src dst cap used size) (ret z)'))

    def test_text_source(self):
        self.check_law('AccessText', 'xtLoad',
                       ('Supervisor', 'ch = load8 source\nstore8 dst ch', 'ch = load8 dst\nstore8 dst ch'),
                       ('AdapterFlow', 'read8 src z (fun (ch : V) =>', 'read8 dst z (fun (ch : V) =>'))

    def test_uname_bypass(self):
        self.check_law('AccessUname', 'xuSafe',
                       ('Platform', 'ok = call userOk out 390 1\nif ok == 0 goto fault',
                        'ok = call userOk out 390 1\nif 1 == 0 goto fault'),
                       ('PlatformFlow', 'eq ok z (ret (wrap z (lit PlatformHexe)))\n      (clear dst size',
                        'eq (lit PlatformHex1) z (ret (wrap z (lit PlatformHexe)))\n      (clear dst size'))

    def test_uname_extent(self):
        self.check_law('AccessUname', 'xuSafe',
                       ('Platform', 'call kZero out 390', 'call kZero out 391'),
                       ('PlatformFlow', 'clear dst size (fun (ignored : V) =>',
                        'clear dst (lit 0x187) (fun (ignored : V) =>'))

    def test_stride(self):
        self.check_law('AccessScan', 'azWalk',
                       ('AccessScan', 'prev (add p asPage)', 'prev (add p (add asPage asPage))'))

    def test_write_grant(self):
        self.check_law('AccessFresh', 'afWrite2',
                       ('AccessFresh', 'ayFlag yes (aeEntry phys two)',
                        'ayFlag yes (alLit (wAnd 0xfffffffffffffffd (pgEntry (aeWord phys) (aeWord two))))'))

    def test_entry_write(self):
        self.check_law('Leaves', 'entry2',
                       ('Leaves', 'writebit = Pte_write_mask & perms;', 'writebit = Pte_write_mask & upper;'))


if __name__ == '__main__':
    unittest.main()
