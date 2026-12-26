"""Re-pin only test copies. No mutation, even with a matching plan, is published."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
import unittest

FIP = Path(__file__).resolve().parents[1]
ROOT = FIP.parents[2]
FORM = ROOT / 'form'
PROFILE = 'FipProfile.form'
STOCK, = re.findall(r'^contract=([0-9a-f]{64})$', (FIP / 'build.sh').read_text(), re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(*args, cwd=ROOT):
    return subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=90, text=True, errors='replace')


def replace(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise AssertionError((path.name, old))
    path.write_text(text.replace(old, new))


def frame(path, root, name='frame', *, stock=True):
    profile = (path / PROFILE).read_bytes()
    entries = re.findall(r'^module (\w+) ', profile.decode(), re.M)
    arch = '2:' + digest(profile) + (':' + STOCK if stock else '') + ' ' + ' '.join(entries)
    return run(FORM, '--proof-frame', root + '.form', name, '--architecture', arch, cwd=path)


def repin(path, root, *, stock=True):
    probe = frame(path, root, 'probe', stock=stock)
    match = re.search(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})',
                      probe.stdout)
    if not match or not probe.returncode:
        raise AssertionError(probe.stdout[-400:])
    profile = path / PROFILE
    old = re.search(r'^module ' + root + r' [0-9a-f]{64}$', profile.read_text(), re.M)
    replace(profile, old.group(), 'module ' + root + ' ' + match[1])


class Admission(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def test_matched_corruptions(self):
        cases = json.loads((FIP / 'test/mutations.json').read_text())
        path = self.work
        for f in FIP.glob('*.form'):
            shutil.copy(f, path)
        original = {p.name: p.read_bytes() for p in path.glob('*.form')}
        checked = {}
        for i, case in enumerate(cases):
            root, law = case['root'], case['reject']
            src = root + '.form'
            touched = {PROFILE, src, *(f for f, _, _ in case['edits'])}
            with self.subTest(index=i, root=root, law=law):
                try:
                    if root not in checked:
                        good = frame(path, root)
                        self.assertEqual(good.returncode, 0, good.stdout[-400:])
                        checked[root] = (path / 'frame').read_bytes()
                    (path / 'frame').write_bytes(checked[root])
                    for f, old, new in case['edits']:
                        replace(path / f, old, new)
                    repin(path, root)
                    bad = frame(path, root)
                    self.assertNotEqual(bad.returncode, 0)
                    self.assertIn('declaration ' + law + ' failed type checking', bad.stdout)
                    self.assertEqual(digest((path / 'frame').read_bytes()), digest(checked[root]))

                    # Positive control on the SAME bad implementation and
                    # plan. Drop independent laws in this scratch copy only:
                    # ArchFlow must still match, or this was not a paired edit.
                    profile = path / PROFILE
                    before, group = profile.read_text().split('module ' + root + ' ')
                    target, sep, after = group.partition('module ')
                    bare = re.sub(r'^law .*\n', '', target, flags=re.M)
                    profile.write_text(before + 'module ' + root + ' ' + bare + sep + after)
                    if root == 'AppStage':
                        stage = path / 'StageProof.form'
                        stage.write_text(stage.read_text().split('def StageData :')[0])
                    else:
                        imported = 'FpOwnership' if root == 'FpExchange' else root + 'Law'
                        replace(path / src, 'import ' + imported, 'import ' + root + 'Flow')
                    replace(profile, 'contract ' + STOCK + '\n', '')
                    repin(path, root, stock=False)
                    # Recomputing the profile hash alone may not downgrade a deployment.
                    dropped = frame(path, root)
                    self.assertNotEqual(dropped.returncode, 0)
                    self.assertIn('architecture', dropped.stdout)
                    self.assertEqual((path / 'frame').read_bytes(), checked[root])
                    weak = frame(path, root, 'flow-only', stock=False)
                    self.assertEqual(weak.returncode, 0, weak.stdout[-400:])
                    self.assertIn('checked ArchFlow_', weak.stdout)
                finally:
                    for f in touched:
                        (path / f).write_bytes(original[f])

    def test_complete_round(self):
        # Isolate the composed 1..8 theorem from the already tested local
        # successor check. With the local theorem omitted, skipping ID 2
        # must still be rejected independently on a matched, repinned plan.
        work = self.work
        for f in FIP.glob('*.form'):
            shutil.copy(f, work)
        sweep = work / 'FpSweep.form'
        sweep.write_text(sweep.read_text().split('theorem SweepNextChecked :')[0])
        replace(work / PROFILE, 'law SweepNextChecked : SweepNext\n', '')
        replace(work / PROFILE, 'contract ' + STOCK + '\n', '')
        repin(work, 'FpRun', stock=False)
        good = frame(work, 'FpRun', stock=False)
        self.assertEqual(good.returncode, 0, good.stdout[-400:])
        before = (work / 'frame').read_bytes()
        replace(work / 'FpRun.form', 'id = id + 1', 'id = id + 2')
        replace(work / 'FpRunFlow.form', 'plus id (lit 0x1)', 'plus id (lit 0x2)')
        repin(work, 'FpRun', stock=False)
        bad = frame(work, 'FpRun', stock=False)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn('declaration BoundedRoundChecked failed type checking', bad.stdout)
        self.assertEqual((work / 'frame').read_bytes(), before)

    def test_confined(self):
        # A malicious plan can try to hide effects behind an unselected
        # branch. The mandatory interpreter visits BOTH paths regardless.
        for f in ('FpWord.form', 'FpAdmission.form', 'AppMapperFlow.form', 'AppMapperLaw.form'):
            shutil.copy(FIP / f, self.work)
        # Isolate this check from the independently stronger retry law.
        law = self.work / 'AppMapperLaw.form'
        law.write_text('import AppMapperFlow\n' + law.read_text()[law.read_text().index('theorem confined_'):])

        def vote():
            return run(FORM, '--check', 'AppMapperLaw.form', cwd=self.work)
        self.assertEqual(vote().returncode, 0)
        plan = self.work / 'AppMapperFlow.form'
        for action in ('read64 pc z (fun (v : V) => retry)', 'write8 pc z z retry',
                       'quot pc z (fun (v : V) => retry)'):
            with self.subTest(action=action):
                shutil.copy(FIP / plan.name, plan)
                replace(plan, 'eq ok z retry (forward t)',
                        'eq ok z (eq z z retry (' + action + ')) (forward t)')
                r = vote()
                self.assertNotEqual(r.returncode, 0)
                self.assertIn('declaration confined_runMapper failed type checking', r.stdout)

    def test_publication(self):
        # Run an independent miniature checkout, never modify the real pins.
        root = self.work
        src = root / 'scripts/kernel/fip'
        shutil.copytree(FIP, src)
        # Mutation targets live solely in the copied fip/ tree. Supply the
        # real read-only compiler, model and work gate to its checked linker.
        for name in ('form', 'FormLang', 'bootstrap'):
            (root / name).symlink_to(ROOT / name)
        for pattern in ('machine', 'recipes', '*.awk', 'check-*.sh',
                        'Words.form', 'BuildABI.form', 'BuildEncoding.form'):
            for path in FIP.parent.glob(pattern):
                (src.parent / path.name).symlink_to(path)
        out = root / 'output'
        cmd = ['bash', src / 'build.sh', out]
        good = run(*cmd)
        self.assertEqual(good.returncode, 0, good.stdout[-400:])
        image = out / 'form-fip'
        admitted = image.read_bytes()

        def refused(needle, *args):
            r = run(*cmd, *args)
            self.assertNotEqual(r.returncode, 0, r.stdout[-400:])
            self.assertIn(needle, r.stdout)
            self.assertEqual(digest(image.read_bytes()), digest(admitted))

        for name, fail in ((PROFILE, 'architecture digest'), ('admit.awk', 'FIP evidence'),
                           ('FpAdmission.form', 'FIP evidence'), ('quote.awk', 'FIP evidence'),
                           ('FpVeneer.form', 'FIP evidence'), ('FpAccess.form', 'closure differs')):
            with self.subTest(name=name):
                path = src / name
                path.write_text(path.read_text() + '\n# different\n')
                try:
                    refused(fail)
                finally:
                    shutil.copy(FIP / name, path)
        # A coordinated repin of the package inventory cannot erase the
        # approval requirement for a law that the publisher already chose.
        base = (src / PROFILE).read_bytes()
        subset = base.replace(b'law StageDataChecked : StageData\n', b'')
        self.assertNotEqual(subset, base)
        (src / PROFILE).write_bytes(subset)
        replace(src / 'build.sh', digest(base), digest(subset))
        try:
            refused('architecture contract differs')
        finally:
            (src / PROFILE).write_bytes(base)
            shutil.copy(FIP / 'build.sh', src / 'build.sh')
        # Even a newly approved digest doesn't authorize relaxing the policy.
        stage = src / 'initial'
        refused('stage digest mismatch', stage, '0' * 64)
        # A reviewed replacement must not conceal drift in the stock actor
        # that would otherwise disappear from the composed profile.
        hashes = run('sha256sum', '--', 'AppStage.form', 'StageProof.form', 'Stage.profile', cwd=stage)
        self.assertEqual(hashes.returncode, 0)
        approval = digest(hashes.stdout.encode())
        stock = src / 'AppStage.form'
        stock.write_text(stock.read_text() + '\n# stale source\n')
        try:
            refused('stock contract rejected', stage, approval)
        finally:
            shutil.copy(FIP / stock.name, stock)
        installed = run('bash', src / 'build.sh', root / 'operator', stage, approval)
        self.assertEqual(installed.returncode, 0, installed.stdout[-500:])
        for name, old, new, error in (
            ('Stage.profile', 'Vote Vote', 'Vote no', 'wrong confinement obligation'),
            ('Stage.profile', 'gate3', 'gate0', 'wrong confinement obligation'),
            ('Stage.profile', 'fipPeek', 'fpCurrent', 'forbidden callee'),
            ('Stage.profile', 'fipPeek', 'fipInput', 'forbidden callee'),
            ('Stage.profile', 'module AppStage', 'module FpEntry', 'invalid stage interface'),
            ('Stage.profile', 'flow runStage', 'trust fpRawRead 2\nflow runStage', 'invalid stage interface'),
            ('StageProof.form', 'import FpAdmission', 'import FpWord', 'stage proof'),
            ('StageProof.form', 'import FpAdmission', 'import FpAdmission\n machine nop', 'declaration'),
            ('AppStage.form', 't = call fipHeld', 't = load64 pc', 'non-scalar'),
            ('AppStage.form', 't = call fipHeld', 't = call fpCurrent', 'forbidden actor call'),
            ('AppStage.form', 'return 1', 'goto send', 'backward branch'),
            ('AppStage.form', 'local t n', 'machine nop\nlocal t n', 'raw instructions'),
            ('AppStage.form', 'return 1', 'pc = pc + 1\n' * 129 + 'return 1', 'oversize actor'),
            ('AppStage.form', 'import StageProof', 'import StageProof\nimport FpEntry', 'actor declaration'),
            ('AppStage.form', 'return 1', 'return 1\x00', 'non-ASCII'),
            ('StageProof.form', ' := admitted', ' := admitted\n' + '#' * 65536, 'too large'),
            ('AppStage.form', 'b = b - 32', 'b = b - 33', 'closure differs'),
        ):
            with self.subTest(file=name, edit=old):
                replace(stage / name, old, new)
                hashes = run('sha256sum', '--', 'AppStage.form', 'StageProof.form', 'Stage.profile', cwd=stage)
                try:
                    self.assertEqual(hashes.returncode, 0)
                    refused(error, stage, digest(hashes.stdout.encode()))
                finally:
                    shutil.copy(FIP / 'initial' / name, stage / name)

        # Prove the exact veneer on the admitted image, then independently
        # damage each of the 87 raw bytes. Do not execute any mutation.
        names = root / 'names'
        names.write_text(subprocess.check_output(['nm', '-n', image], text=True))

        def quote(data):
            raw = subprocess.check_output(['od', '-An', '-v', '-tx1'], input=data)
            return subprocess.run(['awk', '-v', 'names=' + str(names), '-f', FIP / 'quote.awk'],
                                  input=raw, capture_output=True)

        check = src / 'Quoted.form'
        for i in range(-1, 87):
            data = bytearray(admitted)
            if i >= 0:
                data[4096 + i] ^= 1
            proof = quote(data)
            self.assertEqual(proof.returncode, 0)
            check.write_bytes(proof.stdout)
            r = run(FORM, '--check', check)
            if i < 0:
                self.assertEqual(r.returncode, 0, r.stdout)
                self.assertIn('checked linkedVeneer by term', r.stdout)
            else:
                self.assertNotEqual(r.returncode, 0, i)
                self.assertIn('declaration linkedVeneer failed type checking', r.stdout)
        data = bytearray(admitted)
        data[24] ^= 1  # entry PC
        self.assertNotEqual(quote(data).returncode, 0)

        # First generated row, immediately after the veneer. Run the real
        # machine admission on both files; the positive rules out a broken
        # quote directory as the cause of the expected negative verdict.
        for file in src.glob('*.form'):
            (src.parent / file.name).write_text(file.read_text().replace('system implements FipProfile', 'system'))
        modules = re.findall(r'^module (\w+) ', (src / PROFILE).read_text(), re.M)
        machine = ['bash', src.parent / 'machine/check.sh', FORM, 'linux', image, ','.join(modules)]
        exact = run(*machine)
        self.assertEqual(exact.returncode, 0, exact.stdout[-400:])

        def reject_image(candidate, reason):
            image.write_bytes(candidate)
            failure = run(*machine)
            self.assertNotEqual(failure.returncode, 0)
            self.assertIn(reason, failure.stdout)

        data = bytearray(admitted)
        data[4096 + 87] ^= 1
        reject_image(data, 'machine proof rejected')

        # The table and stack proofs assume non-overlapping, zero-filled
        # regions. Require the ELF verifier to reject a shortened reservation
        # and an executable writable segment, not just bad instructions.
        phoff, = struct.unpack_from('<Q', admitted, 32)
        size, count = struct.unpack_from('<HH', admitted, 54)
        segments = [phoff + i * size for i in range(count)]
        writable, = [p for p in segments if struct.unpack_from('<II', admitted, p) == (1, 6)]
        data = bytearray(admitted)
        length, = struct.unpack_from('<Q', data, writable + 40)
        struct.pack_into('<Q', data, writable + 40, length - 4096)
        reject_image(data, 'invalid zero storage')
        data = bytearray(admitted)
        struct.pack_into('<I', data, writable + 4, 7)
        reject_image(data, 'invalid ELF load permissions')


if __name__ == '__main__':
    unittest.main(verbosity=2)
