"""Architecture admission, independent of host-only runtime regressions."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from host_fixture import architecture, stage_host

SRC = Path(__file__).resolve().parent
FORM = os.environ.get('FORM', SRC.parents[1] / 'form')


class VaultAdmission(unittest.TestCase):
    def test_shared_header(self):
        # Every mutant is a well-typed plan that could carry one bank's header.
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            stage_host(root)
            plan = root / 'VaultFlow.form'
            good = plan.read_text()
            start = good.index('def Plan_volBegin')

            def check(name):
                return subprocess.run([FORM, '--check', name + '.form'], cwd=root,
                                      capture_output=True, text=True)

            self.assertEqual(check('VaultScratch').returncode, 0)
            for name, old, new in (
                    ('magic', 'write64 volHeader (lit 0x0) (lit 0x314b5349444d5246)', 'write64 s (lit 0x0) (lit 0x1)'),
                    ('length', 'write64 volHeader (lit 0x8) size', 'write64 s (lit 0x18) size'),
                    ('checksum', 'write64 volHeader (lit 0x10) h1', 'write64 s (lit 0x38) h1'),
                    ('partial word', 'write64 volHeader (lit 0x8) size', 'write32 volHeader (lit 0x8) size'),
                    ('long write', 'runSys fd volHeader (lit 0x18)', 'runSys fd volHeader (lit 0x20)'),
                    ('stale read', 'read64 s (lit 0x38) (fun (h1 : V)', 'read64 volHeader (lit 0x10) (fun (h1 : V)'),
                    ('kept address', 'eq t15 (lit 0x0) (write64 s (lit 0x10) fd',
                     'eq t15 (lit 0x0) (write64 s (lit 0x10) volHeader')):
                with self.subTest(name=name):
                    self.assertEqual(good.count(old, start), 1)
                    plan.write_text(good[:start] + good[start:].replace(old, new))
                    self.assertEqual(check('VaultFlow').returncode, 0)
                    result = check('VaultScratch')
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn('ScratchPublishChecked failed type checking', result.stderr + result.stdout)

    def test_shared_opening(self):
        # Every mutant is a well-typed plan that could act on the first bank's leftovers.
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            stage_host(root)
            plan = root / 'VaultFlow.form'
            good = plan.read_text()

            def check(name):
                return subprocess.run([FORM, '--check', name + '.form'], cwd=root,
                                      capture_output=True, text=True)

            self.assertEqual(check('VaultOpening').returncode, 0)
            for name, law, count, old, new in (
                    ('short header', 'OpenRecover', 1, 'eq t11 (lit 0x18)', 'eq t11 (lit 0x17)'),
                    ('failed stat', 'OpenInspect', 1, '(eq t1 (lit 0x0) (volOwned', '(eq t1 (lit 0x1) (volOwned'),
                    ('failed handle stat', 'OpenServe', 1, 'eq t12 (lit 0x0)', 'eq t12 (lit 0x1)'),
                    ('false good', 'OpenInspect', 1, '        (ret (lit 0x2))))\n', '        (ret (lit 0x1))))\n'),
                    ('trust bad', 'OpenRecover', 1, 'eq t1 (lit 0x1) (read64 volStat', 'eq t1 (lit 0x2) (read64 volStat'),
                    ('long checksum', 'OpenResume', 1, 'volSum h p left', 'volSum h p (lit 0x4000)'),
                    ('short block', 'OpenResume', 1, 'eq t26 left', 'lt t26 left'),
                    ('kept address', 'OpenResume', 2, 'eq t33 h28 (write64 s (lit 0x10) fd',
                     'eq t33 h28 (write64 s (lit 0x10) volHeader'),
                    ('stale stat', 'OpenServe', 1,
                     'read64 s (lit 0x0) (fun (t1 : V) =>\n    eq t1 (lit 0x0) (write64 s (lit 0x0) (lit 0x2)',
                     'read64 volStat (lit 0x30) (fun (t1 : V) =>\n    eq t1 (lit 0x0) (write64 s (lit 0x0) (lit 0x2)')):
                with self.subTest(name=name):
                    self.assertEqual(good.count(old), count)
                    plan.write_text(good.replace(old, new))
                    self.assertEqual(check('VaultFlow').returncode, 0)
                    result = check('VaultOpening')
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(law + 'Checked failed type checking', result.stderr + result.stdout)

    def test_repinned_faults(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            profile = stage_host(root)
            frame = root / 'frame'
            inputs = {n: (root / n).read_text() for n in ('Vault.form', 'VaultFlow.form', 'VaultCloseFlow.form')}

            def check():
                return subprocess.run([FORM, '--proof-frame', '--architecture', architecture(profile),
                                       'Vault.form', 'frame'],
                                      cwd=root, capture_output=True, text=True)

            baseline = check()
            self.assertEqual(baseline.returncode, 0, baseline.stderr)
            good = frame.read_bytes()
            original = profile.read_text()
            cases = [
                ('owner', 'volOwned', 'if uid != t', 'if uid == t'),
                ('links', 'volInspect', 'if t != 1 goto bad\nt = load64', 'if t != 2 goto bad\nt = load64'),
                ('polynomial', 'volSum_loop', 'h * 65599', 'h * 65598'),
                ('pending recovery', 'volRecover', 'name = addr volImage', 'name = addr volPending'),
                ('short read', 'volRecover_loop', 'if t != n goto bad', 'if t == n goto bad'),
                ('exclusive lock', 'volOpenAt', 'dir 6 0 0 73', 'dir 5 0 0 73'),
                ('exclusive create', 'volBegin', '0xa00c2', '0xa0042'),
                ('header length', 'volPublish', 'if t != VaultDisk_size goto bad\nt = call runSys fd',
                 'if t != 8 goto bad\nt = call runSys fd'),
                ('file sync', 'volPublish', 'fd 0 0 0 74', 'fd 0 0 0 3'),
                ('directory sync', 'volPublish', 'dir 0 0 0 74\nif t != 0 goto bad\nt = load64',
                 'dir 0 0 0 3\nif t != 0 goto bad\nt = load64'),
                ('close skipped', 'volClose', 'if dir == 0 goto done', 'if dir != 0 goto done'),
                ('commit length', 'volIOAt', 'call volPublish s dir fd a', 'call volPublish s dir fd n'),
                # Change both code and its exact plan. The independent laws must still reject.
                ('rename', 'VaultDurable', 'dir from dir dest 264', 'dir from dir dest 265',
                 '(lit 0x108)', '(lit 0x109)'),
                ('recover checksum', 'VaultRecoveryChecked', 'load64 p VaultDisk_checksum',
                 'load64 p VaultDisk_length', 'volHeader (lit 0x10) (fun (t33',
                 'volHeader (lit 0x8) (fun (t33'),
                ('room', 'VaultStageChecked', 'volLimit - a', 'volLimit - b', 'sat (lit 0x4000000) a', 'sat (lit 0x4000000) b'),
                ('append position', 'VaultStageChecked', 'if a != t goto invalid\nt = volLimit', 'if b != t goto invalid\nt = volLimit',
                 'eq a t33', 'eq b t33'),
                ('offset', 'VaultStageChecked', 'a + VaultDisk_size\nt = call runSys fd buf n off 18',
                 'a + 8\nt = call runSys fd buf n off 18', 'plus a (lit 0x18)) (lit 0x12)', 'plus a (lit 0x8)) (lit 0x12)'),
                ('short write', 'VaultStageChecked', 'if t != n goto poison\nh =', 'if t != b goto poison\nh =', 'eq t39 n', 'eq t39 b'),
                ('poison', 'VaultStageChecked', 'poison:\nstore64 s 2', 'poison:\nstore64 s 1',
                 'write64 volState (lit 0x0) (lit 0x2)', 'write64 volState (lit 0x0) (lit 0x1)'),
                ('extent', 'VaultStageChecked', 't = a + n', 't = a + b', 'plus a n', 'plus a b'),
                ('stage checksum', 'VaultStageChecked', 'call volSum h buf n', 'call volSum h buf b', 'volSum h41 buf n', 'volSum h41 buf b'),
                ('active commit', 'VaultStageChecked', 'if t != 1 goto invalid\nt = load64 s 48\nif a != t goto invalid\nfd =',
                 'if t != 0 goto invalid\nt = load64 s 48\nif a != t goto invalid\nfd =',
                 'eq t49 (lit 0x1)', 'eq t49 (lit 0x0)'),
                ('commit length', 'VaultStageChecked', 'if a != t goto invalid\nfd =', 'if b != t goto invalid\nfd =', 'eq a t51', 'eq b t51'),
                ('publish argument', 'VaultStageChecked', 'volPublish s dir fd a', 'volPublish s dir fd n', 'dir6 fd53 a', 'dir6 fd53 n'),
                ('live after close', 'VaultCloseChecked', 'store64 s 2\nstore64 s 0 8', 'store64 s 1\nstore64 s 0 8',
                 '(write64 s z (lit 0x2)', '(write64 s z (lit 0x1)'),
                ('kept directory', 'VaultCloseChecked', 'store64 s 2\nstore64 s 0 8', 'store64 s 2\nstore64 s 1 8',
                 '(write64 s (lit 0x8) z', '(write64 s (lit 0x8) (lit 0x1)'),
                ('sync for close', 'VaultCloseChecked', 'dir 0 0 0 3\ndone:', 'dir 0 0 0 74\ndone:',
                 'runSys dir z z z (lit 0x3)', 'runSys dir z z z (lit 0x4a)'),
            ]
            for label, decl, old, new, *plan in cases:
                with self.subTest(fault=label):
                    profile.write_text(original)
                    if not plan:
                        decl = 'ArchFlow_' + decl
                    flow = 'VaultCloseFlow.form' if decl == 'VaultCloseChecked' else 'VaultFlow.form'
                    for name, text in inputs.items():
                        (root / name).write_text(text)
                    for name, pair in [('Vault.form', (old, new)), (flow, plan)]:
                        body = inputs[name]
                        prefix = ''
                        if decl == 'VaultStageChecked':
                            marker = 'proc volIOAt ' if name == 'Vault.form' else 'def Plan_volIOAt '
                            prefix, body = body.split(marker)
                            prefix += marker
                        if pair:
                            # Both paths have their own copy of these continuations.
                            duplicated = label in ('poison', 'recover checksum')
                            repeats = 2 if duplicated and name == 'VaultFlow.form' else 1
                            self.assertEqual(body.count(pair[0]), repeats)
                            body = body.replace(*pair)
                        (root / name).write_text(prefix + body)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(r'(?m)^module Vault [0-9a-f]{64}$',
                                             'module Vault ' + digest[1], original)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    if label == 'pending recovery':
                        self.assertEqual(rejected.stderr, 'undeclared or mismatched architecture call or procedure\n')
                    else:
                        self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), good)
