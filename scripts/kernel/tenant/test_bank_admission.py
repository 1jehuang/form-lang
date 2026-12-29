"""No KVM needed. Verify the actual --pair artifacts and reject detached variants.

Run after scripts/kernel/build.sh form-kernel. Changes stay inside a fresh
scratch directory. No changed code or changed image is ever executed.
"""

import hashlib
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
APPROVED, = re.findall(r'^contract=([0-9a-f]{64})$', (HERE / 'launcher.sh').read_text(), re.M)
IMAGES = ('form-kernel', 'form-kernel.elf', 'seal', 'pack')


def run(directory, *cmd, data=None, bad=None, timeout=40):
    # Strict architecture checks replay every peer in the 48-module profile.
    if '--architecture' in cmd:
        timeout = max(timeout, 300)
    result = subprocess.run(cmd, cwd=directory, input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout,
                            env={'PATH': '/usr/bin:/bin', 'LC_ALL': 'C'})
    log = result.stdout.decode()
    if bad is None:
        if result.returncode != 0:
            raise AssertionError((cmd[0], result.returncode, log[-500:]))
    elif result.returncode <= 0 or bad not in log:
        raise AssertionError((cmd[0], result.returncode, bad, log[-500:]))
    return log


REFLEXIVE_CLASH = '''import BankAnswerGoal
import BankBase
import BankCellLapDefs

# A relation that every state has with itself cannot also fix a stored word.
theorem reflClash (V S : Type1) (plus : V -> V -> V) (view : S -> V -> V) (poke : V -> V -> S -> S)
    (own : S -> S -> Prop) (state addr field : V) (law : BLBack V S view poke) (refl : TReflexive S own)
    (fixed : BABase V S plus view own state addr field) (s : S) (x : V) : BSIdent V x addr :=
  let q := plus state field;
  let t := poke q x s;
  fixed t t (refl t) (BSIdent V x addr) (fun (a b : BSIdent V (view t q) addr) =>
    law q x s (fun (w : V) => BSIdent V w addr -> BSIdent V x addr)
      (fun (h : BSIdent V x addr) => h) a)
'''


def change(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError((path, old))
    path.write_text(text.replace(old, new))


def closure(directory, module):
    # Test only. Remove the *pin* as an explanation of semantic rejection.
    # As in linked.py, walk known imports depth first, deferring traversal
    # of newly requested modules to the following pass. A direct import
    # can also be a transitive one; FIFO order would give the wrong digest.
    imports, h = {}, hashlib.sha256()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        if name in imports:
            for child in imports[name]:
                visit(child)
        else:
            data = (directory / (name + '.form')).read_bytes()
            h.update(name.encode() + b'\0' + data + b'\0')
            imports[name] = re.findall(r'^import (\w+)$', data.decode(), re.M)

    while True:
        before, seen = len(imports), set()
        visit(module)
        if len(imports) == before:
            return h.hexdigest()


def repin(directory):
    profile = directory / 'BanksProfile.form'
    modules = re.findall(r'^module (\w+) ([a-f0-9]+)$', profile.read_text(), re.M)
    for module, old in modules:
        new = closure(directory, module)
        if old != new:
            change(profile, f'module {module} {old}', f'module {module} {new}')
    return '2:' + hashlib.sha256(profile.read_bytes()).hexdigest() + ':' + APPROVED + ' ' + ' '.join(
        m for m, _ in modules)


class Admission(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.dir = Path(tmp.name)
        cls.stage = cls.dir / 'launcher'
        cls.src = cls.stage / 'src'
        cls.compiler = cls.stage / 'form'
        shutil.copyfile(OUT / IMAGES[1], cls.dir / IMAGES[1])
        # The same checked publication stage is also the positive control.
        run(cls.dir, 'bash', HERE / 'launcher.sh', cls.dir, timeout=300)
        for file in (*IMAGES, 'form-kernel.host.work'):
            if (cls.dir / file).read_bytes() != (OUT / file).read_bytes():
                raise AssertionError(f'stale publication: {file}')

    def fresh(self):
        tmp = tempfile.TemporaryDirectory(dir=self.dir)
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def test_profile_closures(self):
        profile = (self.src / "BanksProfile.form").read_text()
        modules = re.findall(r"^module (\w+) ([a-f0-9]+)$", profile, re.M)
        self.assertEqual(len(modules), 48)
        self.assertTrue(profile.endswith('contract ' + APPROVED + '\n'))
        for name, digest in modules:
            self.assertEqual(closure(self.src, name), digest, name)

    def test_required_inputs(self):
        # Use the *normal* entry point with a local sentinel standing in
        # for a previous publication. Omit unrelated later-stage inputs.
        tree = self.fresh()
        kernel = tree / 'scripts/kernel'
        host = kernel / 'tenant'
        host.mkdir(parents=True)
        (kernel / 'machine').symlink_to(HERE.parent / 'machine')
        (tree / 'bootstrap').symlink_to(ROOT / 'bootstrap')
        (tree / 'form').symlink_to(ROOT / 'form')
        for p in (HERE.parent / 'build.sh', HERE.parent / 'check-model.sh',
                  HERE / 'launcher.sh', HERE / 'launcher.sha256'):
            shutil.copy2(p, tree / p.relative_to(ROOT))
        for line in (host / 'launcher.sha256').read_text().splitlines():
            path = Path(line.split()[1])
            (tree / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, tree / path)
        prior = tree / '.lake/serverless/form-kernel'
        prior.parent.mkdir(parents=True)
        prior.write_bytes(b'prior')
        run(tree, 'sha256sum', '-c', '--strict', '--status', host / 'launcher.sha256')
        for path in (host / 'BankMailbox.form', host / 'BankSwapTrace.form', host / 'BankClean.form', kernel / 'HandoffContext.form',
                     host / 'BankService.form', host / 'BankServiceData.form', host / 'BankServicePump.form',
                     host / 'BankServiceQuantum.form', host / 'LaunchTimer.form', host / 'BankQuantum.form',
                     host / 'BankNeutral.form', host / 'LaunchCheckRun.form',
                     host / 'HostFilter.form', host / 'HostFilterFlow.form', host / 'HostFilterLaw.form',
                     host / 'BankConfined.form', host / 'BankWords.form',
                     host / 'BankMapped.form', host / 'BankPlaced.form',
                     host / 'bank-quote.awk', host / 'launcher.sh', host / 'launcher.sha256'):
            with self.subTest(file=path.name):
                original = path.read_bytes()
                if path.suffix == '.form':
                    path.unlink()
                else:
                    path.write_bytes(original + b'# stale\n')
                run(tree, 'bash', kernel / 'build.sh', 'form-kernel', bad='missing or changed launcher evidence')
                self.assertEqual(prior.read_bytes(), b'prior')
                path.write_bytes(original)

    def test_filter_tape(self):
        # A consistent change to the shared tape passes the installation
        # law, but must not inherit approval for the reviewed program.
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        change(src / 'HostFilter.form', '0x8000000000000006 240', '0x7fff000000000006 240')
        change(src / 'HostFilterFlow.form', '(lit 0xf0) (lit 0x8000000000000006)',
               '(lit 0xf0) (lit 0x7fff000000000006)')
        self.reject_rewritten_contract(src, 'HostFilter.form')

    def test_filter_installation(self):
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        change(src / 'HostFilter.form', 'if rc != 0 goto bad\nrc = call bankDrive',
               'if rc != 1 goto bad\nrc = call bankDrive')
        change(src / 'HostFilterFlow.form', 'eq rc z start bad', 'eq rc one start bad')
        run(src, self.compiler, '--check', 'HostFilterFlow.form')
        run(src, self.compiler, '--assembly', '--architecture', repin(src), 'HostFilter.form',
            'wrong.s', bad='declaration HostDriveChecked failed type checking')
        self.assertFalse((src / 'wrong.s').exists())

    def test_erased_volume(self):
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        change(src / 'BankVolume.form', 's = addr bankVolumeB\ngoto request', 's = addr bankVolumeA\ngoto request')
        change(src / 'BankVolumeCore.form', 'request bankVolumeB', 'request bankVolumeA')
        run(src, self.compiler, '--check', 'BankVolumeCore.form')
        run(src, self.compiler, '--assembly', '--architecture', repin(src), 'BankVolume.form',
            'wrong.s', bad='invalid, cyclic or excessive architecture flow')
        self.assertFalse((src / 'wrong.s').exists())

    def test_right_volume_ownership(self):
        # Substituting A for B outright erases a flow parameter, so the
        # structural check rejects it before either owner law. Keep B live
        # (under a wrong owner), but make the two valid owners share A.
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        change(src / 'BankVolume.form', 'if owner != 1 goto bad\ns = addr bankVolumeB\ngoto request',
               'if owner == 1 goto first\nif owner != 2 goto bad\ns = addr bankVolumeB\ngoto request')
        change(src / 'BankVolumeCore.form', 'eq owner (lit 0x1) (request bankVolumeB) bad',
               'eq owner (lit 0x1) (request bankVolumeA) (eq owner (lit 0x2) (request bankVolumeB) bad)')
        # Transport only the dead branch of the left proof. Neither
        # proposition nor the right proof is changed.
        change(src / 'BankVolumeLaw.form', 'eq (lit 0x0) (lit 0x1) (request bankVolumeB) bad',
               'eq (lit 0x0) (lit 0x1) (request bankVolumeA) (eq (lit 0x0) (lit 0x2) (request bankVolumeB) bad)')
        run(src, self.compiler, '--check', 'BankVolumeCore.form')
        run(src, self.compiler, '--assembly', '--architecture', repin(src), 'BankVolume.form',
            'wrong.s', bad='declaration bankVolumeRight failed type checking')
        self.assertFalse((src / 'wrong.s').exists())

    def test_semantics_not_only_digests(self):
        cases = [
            ('BankVolume', 'if owner == 0 goto first\nif owner != 1 goto bad\ns = addr bankVolumeB\ngoto request',
             'if owner == 1 goto first\nif owner != 0 goto bad\ns = addr bankVolumeB\ngoto request',
             'BankVolumeCore', 'eq owner (lit 0x0) (request bankVolumeA)\n    (eq owner (lit 0x1)',
             'eq owner (lit 0x1) (request bankVolumeA)\n    (eq owner (lit 0x0)', 'bankVolumeLeft'),
            ('BankMatch', 'i = 0', 'i = 1', 'BankMatchFlow',
             'scan image reference (lit 0x0)', 'scan image reference (lit 0x1)', 'bmEnter'),
            ('BankCut', 'x = x & 0x700', 'x = x & 0x500', 'BankCutFlow',
             'band f (lit 0x700)', 'band f (lit 0x500)', 'BankPointChecked'),
            ('BankClean', 'call bankCopy base blank 0x4b000', 'call bankCopy base blank 0x4afff',
             'BankCleanFlow', 'copy base blank (lit 0x4b000)', 'copy base blank (lit 0x4afff)', 'BankRebuildChecked'),
            ('BankCpu', 'call bankCopy to from 0xb000', 'call bankCopy to from 0xafff',
             'BankCpuFlow', '0xb000', '0xafff', 'BankSeedChecked'),
            ('BankIO', 'base = load64 s Bank_right', 'base = load64 s Bank_left', 'BankIOFlow',
             'select (lit 0x18)', 'select (lit 0x10)', 'bankFixedDispatch'),
            ('BankTurn', 'call bankReset cpu code', 'call bankReset run code', 'BankTurnFlow',
             'let clean := reset cpu code', 'let clean := reset run code', 'bankGuardedExchange'),
            ('BankTurn', 'call bankVolumeClose owner', 'call bankVolumeClose 1', 'BankTurnFlow',
             '(release owner (fun', '(release one (fun', 'bankRetireOwnBit'),
            # Swap both records. Dropping one would fail the flow's inputs first.
            ('BankVolume', 's = addr bankVolumeB\ngoto close\nfirst:\ns = addr bankVolumeA\nclose:',
             's = addr bankVolumeA\ngoto close\nfirst:\ns = addr bankVolumeB\nclose:', 'VaultCloseFlow',
             '(volClose bankVolumeA (fun (rc : V) => ret rc))\n    (eq owner (lit 0x1) (volClose bankVolumeB',
             '(volClose bankVolumeB (fun (rc : V) => ret rc))\n    (eq owner (lit 0x1) (volClose bankVolumeA',
             'bankVolumeRelease'),
            ('Monitor', 't = call bankMatch\nif t != 1', 't = call bankMatch\nif t != 0', 'LaunchCutVmFlow',
             'eq ok one second bad', 'eq ok (lit 0x0) second bad', 'lcLayoutChecked'),
        ]
        for module, old, new, flow, text, mutation, law in cases:
            with self.subTest(module=module):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / (module + '.form'), old, new)
                change(src / (flow + '.form'), text, mutation)
                run(src, self.compiler, '--check', flow + '.form')
                run(src, self.compiler, '--assembly', '--architecture', repin(src), module + '.form',
                    'wrong.s', bad='declaration ' + law + ' failed type checking')
                self.assertFalse((src / 'wrong.s').exists())
        # An unpaired executable change, even with fresh source pins, must
        # fail the actual control-flow correspondence, not a lower law.
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        mount = re.search(r'vm 0 2 0 0x[0-9a-f]+ a', (src / 'BankMap.form').read_text())[0]
        change(src / 'BankMap.form', mount, mount.replace('vm 0 2', 'vm 0 0'))
        run(src, self.compiler, '--assembly', '--architecture', repin(src), 'BankMap.form',
            'wrong.s', bad='declaration ArchFlow_bankMount failed type checking')
        self.assertFalse((src / 'wrong.s').exists())
        change(src / 'ScheduleFlow.form', 'loadFP (plus thread (lit 0x200))', 'loadFP (plus thread (lit 0x100))')
        run(src, self.compiler, '--check', 'ScheduleFlow.form')
        run(src, self.compiler, '--check', 'HandoffContext.form', bad='declaration HCRestoreChecked failed type checking')

    def test_scheduler(self):
        # Mutate the live implementation AND the exact registered plan.
        for name, code, old, new, target, replacement, law in [
            ('BankIO', 'BankQuantumFlow', 'store64 s 0 Bank_credit', 'store64 s 1 Bank_credit',
             'let spend := write64 s z z', 'let spend := write64 s z one', 'BQQuantumChecked'),
            ('BankIO', 'BankQuantumFlow', 'if rc > 1 goto turn', 'if rc > 2 goto turn',
             'lt one v turn spend', 'lt (lit 0x2) v turn spend', 'BQQuantumChecked'),
            ('Monitor', 'LaunchTimer', 'vm 0xae71 p', 'vm 0xae70 p',
             'let submit := ioctl (lit 0xae71)', 'let submit := ioctl (lit 0xae70)', 'lcTimerChecked'),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / (name + '.form'), old, new)
                change(src / (code + '.form'), target, replacement)
                run(src, self.compiler, '--assembly', '--architecture', repin(src), name + '.form',
                    'wrong.s', bad='declaration ' + law + ' failed type checking')
                self.assertFalse((src / 'wrong.s').exists())

    def reject_rewritten_contract(self, src, module):
        # The old approval must reject even a consistent implementation,
        # plan and proof. Never adopt the proposed replacement key.
        sealed = repin(src)
        run(src, self.compiler, '--check', '--architecture', sealed, module,
            bad='architecture contract differs; computed SHA256:')
        # Isolate the *additional* service or two-run obligation in this
        # disposable fixture. Ordinary V2 without the deployment seal must
        # still accept the local proof. No assembly is emitted or installed.
        profile = src / 'BanksProfile.form'
        change(profile, 'contract ' + APPROVED + '\n', '')
        ordinary = '2:' + hashlib.sha256(profile.read_bytes()).hexdigest()
        run(src, self.compiler, '--check', '--architecture',
            ordinary + ' ' + sealed.split(' ', 1)[1], module)

    def test_service_composition(self):
        # Change all three layers together. Old architecture laws still
        # check after repinning. The independent service proof must not.
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        change(src / 'BankIO.form', 'call portPump 0\ncall portPump 1', 'call portPump 1\ncall portPump 0')
        for name, count in [('BankIOFlow', 1), ('BankIOLaw', 2)]:
            path = src / (name + '.form')
            text = path.read_text()
            old = 'pump z (fun (a : V) => pump one'
            self.assertEqual(text.count(old), count)
            path.write_text(text.replace(old, 'pump one (fun (a : V) => pump z'))
        self.reject_rewritten_contract(src, 'BankIO.form')
        run(src, self.compiler, '--check', 'BankServiceBurst.form',
            bad='declaration bsBurstCoupled failed type checking')

    def test_reset_residue(self):
        # Leave one departing seed byte uncleared in the code, the plan and
        # both uses in its law. All of those agree. The two-run proof must not.
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        for name, count in [('BankClean', 1), ('BankCleanFlow', 1), ('BankCleanLaw', 2)]:
            path = src / (name + '.form')
            text = path.read_text()
            self.assertEqual(text.count('0x4b000'), count)
            path.write_text(text.replace('0x4b000', '0x4afff'))
        self.reject_rewritten_contract(src, 'BankClean.form')
        run(src, self.compiler, '--check', 'BankNeutral.form',
            bad='declaration bnExactRebuild failed type checking')

    def test_joined_owner(self):
        # Each derived rule must keep its exact owner, mapping predicate and
        # guards. A plan edit must reach the joined root through its imports.
        for name, old, new, law in [
            ('BankConfined', 'BLResetParts S Pending Held', 'BLResetParts S Held Held', 'bankConfinedRuns'),
            ('BankConfined', 'BLSwapParts S Held Pending', 'BLSwapParts S Held Held', 'bankConfinedRuns'),
            ('BankTurnFlow', 'eq rc one clean bad', 'eq rc one bad clean', 'bankGuardedExchange'),
            ('BankTurnFlow', '(eq n owner ok change)', '(eq n owner change ok)', 'bankGuardedExchange'),
            ('BankCpuFlow', '(switch (lit 0x10) segB segA z)', '(switch (lit 0x10) segA segB z)', 'BankExchangeChecked'),
            ('BankWords', 'def bw1 : W64 := 0x1\n', 'def bw1 : W64 := 0x2\n', None),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / (name + '.form'), old, new)
                run(src, self.compiler, '--check', 'BankConfined.form',
                    bad=f'declaration {law} failed type checking' if law else 'failed type checking')

    def test_joined_layout(self):
        # Certificates must come from this mount's banks and from its success.
        # An edit to the preflight or an insertion must reach the joined root.
        for name, old, new, law in [
            ('BankPlaced', 'region state vm a b image limit top bw1)', 'region state vm b a image limit top bw1)', 'bankPlacedRuns'),
            ('BankPlaced', 'region state vm a b image limit top bw1)', 'region state vm a b image limit top bw0)', 'bankPlacedRuns'),
            ('BankMapped', '(frame : BFFrame W64 (fun (w : W64) => w) plus sat less a b image limit top)',
             '(frame : BFFrame W64 (fun (w : W64) => w) plus sat less b a image limit top)', 'bankMappedParts'),
            ('BankMapCore', 'pair a b (pair a image (pair b image vacant))', 'pair a image (pair b image vacant)', None),
            ('BankMapCore', '(lit 0x234000) (plus ram start)', '(lit 0x235000) (plus ram start)', None),
            ('BankMapCore', 'let split := lit 0x181000;', 'let split := lit 0x180000;', None),
            ('BankMapCore', '(lit 0x234000) (plus ram start)', '(lit 0x236000) (plus ram start)', None),
            ('BankMapCore', 'let split := lit 0x181000;', 'let split := lit 0x17f000;', None),
            ('BankMapCore', '(lit 0x234000) (plus ram start)', '(lit 0x237000) (plus ram start)', None),
            ('BankMapCore', 'let split := lit 0x181000;', 'let split := lit 0x17e000;', None),
            ('BankMapCore', '(lit 0x234000) (plus ram start)', '(lit 0x239000) (plus ram start)', None),
            ('BankMapCore', 'let split := lit 0x181000;', 'let split := lit 0x17c000;', None),
            ('BankMapCore', '(lit 0x234000) (plus ram start)', '(lit 0x23a000) (plus ram start)', None),
            ('BankMapCore', 'let split := lit 0x181000;', 'let split := lit 0x17b000;', None),
            ('BankMapCore', '(lit 0x234000) (plus ram start)', '(lit 0x234000) (plus ram z)', None),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / (name + '.form'), old, new)
                run(src, self.compiler, '--check', 'BankPlaced.form',
                    bad=f'declaration {law} failed type checking' if law else 'failed type checking')

    def test_joined_turn(self):
        # Two runs must rotate to the same bank through the actual plans. An
        # edit that lets one reach success early or skip a guard must fail.
        for old, new, law in [
            ('(eq n owner ok change)', '(eq n owner change ok)', 'bankRotatePair'),
            ('eq rc one clean bad', 'eq rc one bad clean', 'bankRotatePair'),
            ('eq rc one ok bad', 'eq rc one ok ok', 'bankRotatePair'),
            ('lt one n bad (eq n owner ok change)', 'eq n owner ok change', 'bankRotatePair'),
            ('(drain ret)', 'ok', 'bankRotatePair'),
            ('lt one owner bad', 'lt one owner (ret owner)', 'brNextPair'),
            ('(ret (bxor owner one))', '(ret (bor owner one))', 'brNextPair'),
            ('let after := choose retired;', 'let after := ret code;', 'brRetirePair'),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / 'BankTurnFlow.form', old, new)
                run(src, self.compiler, '--check', 'BankTurnFlow.form')
                run(src, self.compiler, '--check', 'BankServiceRotate.form',
                    bad=f'declaration {law} failed type checking')

    def test_joined_drain(self):
        # Both runs must leave the final poll loop with one nonzero report.
        for old, new in [
            ('(ret (lit 0x101))', '(ret z)'),
            ('ret (plus f one)', 'ret f'),
            ('(report (bor f (lit 0x2)))', '(report a)'),
            ('(peer (bor f one))', '(peer b)'),
            ('eq a one wait', 'eq a one (ret a)'),
            ('eq b one wait done', 'eq b one wait (ret a)'),
            ('read64 state (lit 0x58) (fun (f : V) => eq a z', 'read64 state (lit 0x50) (fun (f : V) => eq a z'),
            ('pump one (fun', 'pump state (fun'),
            ('status one (check a)', 'status state (check a)'),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / 'BankTurnFlow.form', old, new)
                run(src, self.compiler, '--check', 'BankTurnFlow.form')
                run(src, self.compiler, '--check', 'BankServiceDrain.form',
                    bad='declaration bdBack failed type checking')

    def test_joined_switch(self):
        # Every stage of the owner exchange and reset is checked in both runs.
        for module, law, edits in [
            ('BankCpuFlow.form', 'bankExchangePair', [
                ('(check (lit 0x183000) load)', '(check (lit 0x182000) load)'),
                ('(check (lit 0x183000) load)', '(check (lit 0x181000) load)'),
                ('(check (lit 0x183000) load)', '(check (lit 0x180000) load)'),
                ('(check (lit 0x183000) load)', '(check (lit 0x17e000) load)'),
                ('(check (lit 0x183000) load)', '(check (lit 0x17d000) load)'),
                ('(check (lit 0x183000) load)', '(fun (v : V) => load)'),
                ('(check (lit 0x183000) load)', '(check (lit 0x16f000) load)'),
                ('(switch (lit 0x18) segA segB one)', '(switch (lit 0x18) segB segA one)'),
                ('(switch (lit 0x10) segB segA z)', '(switch (lit 0x10) segB segA one)'),
                ('(check z publish)', '(check one publish)'),
                ('replace vm ram limit top (check one install)', 'replace vm ram limit top (fun (v : V) => install)'),
                ('stop cpu run regs (check one root)', 'root'),
            ]),
            ('BankCleanFlow.form', 'bankResetPair', [
                ('scalars cpu (guard one finish)', 'finish'),
                ('(rebuild ram (guard one reset))', 'reset'),
                ('point cpu ram code (guard one', 'point cpu ram code (guard z'),
                ('control cpu (guard z (ret one))', 'control cpu (guard one (ret one))'),
            ]),
        ]:
            for old, new in edits:
                with self.subTest(mutation=new):
                    src = self.fresh() / 'src'
                    shutil.copytree(self.src, src)
                    change(src / module, old, new)
                    run(src, self.compiler, '--check', module)
                    run(src, self.compiler, '--check', 'BankServiceSwitch.form',
                        bad=f'declaration {law} failed type checking')

    def test_joined_burst(self):
        # The turn and the burst must agree on the owner, command and next bank.
        for old, new in [
            ('(sat cmd (lit 0xf0000000))', '(sat cmd (lit 0xf0000100))'),
            ('(rotate cpu run i', '(rotate cpu run p'),
            ('BSNext V less turn (lit bsOne)', 'BSNext V less turn (lit bsZero)'),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / 'BankServiceTurn.form', old, new)
                run(src, self.compiler, '--check', 'BankServiceTurn.form')
                for module, law in [('BankServiceTurned.form', 'bankTurnFits'),
                                    ('BankServiceJoin.form', 'bankBurstTurn')]:
                    run(src, self.compiler, '--check', module,
                        bad=f'declaration {law} failed type checking')

    def test_release_step_rejects_changed_plans(self):
        close = '(runSys dir z z z (lit 0x3) (fun (rc : V) => ret z))'
        for old, new, law in [
            ('(write64 s (lit 0x8) z', '(write64 s (lit 0x10) z', 'bankClosePair'),
            (close, close.replace('0x3', '0x4'), 'bankClosePair'),
            (close, close.replace('ret z', 'ret dir'), 'bankClosePair'),
            ('eq owner (lit 0x0) (volClose bankVolumeA', 'eq owner (lit 0x0) (volClose bankVolumeB', 'bankReleasePair'),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / 'VaultCloseFlow.form', old, new)
                run(src, self.compiler, '--check', 'VaultCloseFlow.form')
                run(src, self.compiler, '--check', 'BankTurnState.form',
                    bad=f'declaration {law} failed type checking')

    def test_status_step_rejects_changed_plans(self):
        for old, new, law in [
            ('(ret z) (ret (lit 0x1))', '(ret a) (ret (lit 0x1))', 'bankInfoPair'),
            ('eq fault z pending bad)', 'eq fault z pending (ret fault))', 'bankInfoPair'),
            ('read64 out (lit 0x10)', 'read64 out (lit 0x18)', 'bankInfoPair'),
            ('(info a ao ae ret) (info b', '(info b bo be ret) (info b', 'bankStatusPair'),
            ('(info b bo be ret) (ret (lit 0x2))', '(info b bo be ret) (info a ao ae ret)', 'bankStatusPair'),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / 'PortStatusFlow.form', old, new)
                run(src, self.compiler, '--check', 'PortStatusFlow.form')
                run(src, self.compiler, '--check', 'BankTurnState.form',
                    bad=f'declaration {law} failed type checking')

    def test_finish_step_rejects_changed_plans(self):
        for module, old, new, law in [
            ('PortDriveFlow', 'eq rc z ok fault)', 'eq rc z fault ok)', 'bankInputPair'),
            ('PortDriveFlow', 'write64 account (lit 0x10) one ok', 'write64 account (lit 0x18) one ok', 'bankInputPair'),
            ('PortDriveFlow', '(write64 handle z (lit 0x2) close) ok)', 'close ok)', 'bankInputPair'),
            ('PortFlow', '(close b b (lit 0x3)', '(close b b (lit 0x0)', 'bankEndPair'),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / (module + '.form'), old, new)
                run(src, self.compiler, '--check', module + '.form')
                run(src, self.compiler, '--check', 'BankTurnState.form',
                    bad=f'declaration {law} failed type checking')

    def test_pump_step_rejects_changed_plans(self):
        for module, old, new, law in [
            ('PortDriveFlow', '(band (plus head rc) (lit 0x3fffff))', '(plus head rc)', 'bankFlushPair'),
            ('PortDriveFlow', '(lt count rc bad (progress rc))', '(progress rc)', 'bankFlushPair'),
            ('PortDriveFlow', '(plus (plus queue (lit 0x18)) head)', '(plus queue (lit 0x18))', 'bankFlushPair'),
            ('PortDriveFlow', '(sat used rc) ok', 'used ok', 'bankFlushPair'),
            ('PortDriveFlow', '(close account queue fd (fun (ignored : V) => ok)) ok)', 'ok ok)', 'bpQueuePair'),
            ('PortDriveFlow', 'close account out output (fun (b : V)', 'close account err output (fun (b : V)', 'bankCyclePair'),
            ('PortDriveFlow', 'finish account err error (fun (b : V)', 'finish account out error (fun (b : V)', 'bankCyclePair'),
            ('PortDriveFlow', 'eq (band a b) z fail', 'eq a z fail', 'bankCyclePair'),
            ('PortFlow', '(cycle b bo be (lit 0x3)', '(cycle b ao be (lit 0x3)', 'bankPumpPair'),
            ('PortFlow', '(cycle a ao ae (lit 0x0) (lit 0x1)', '(cycle a ao ae (lit 0x0) (lit 0x4)', 'bankPumpPair'),
        ]:
            with self.subTest(mutation=new):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / (module + '.form'), old, new)
                run(src, self.compiler, '--check', module + '.form')
                run(src, self.compiler, '--check', 'BankTurnState.form',
                    bad=f'declaration {law} failed type checking')

    def test_burst_rejects_a_different_pump(self):
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        text = (src / 'BankBurstRuns.form').read_text()
        head, proof = text.split(' :=\n', 1)
        pump = 'sys portA portB outA errA outB errB) data seed'
        self.assertEqual(head.count(pump), 1)
        head = head.replace(pump, 'sys portB portA outA errA outB errB) data seed')
        (src / 'BankBurstRuns.form').write_text(head + ' :=\n' + proof)
        run(src, self.compiler, '--check', 'BankBurstRuns.form',
            bad='declaration bankBurstRuns failed type checking')

    def test_service_join_uses_the_proved_statements(self):
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        text = (src / 'BankTurnService.form').read_text()
        # The burst must be proved about the same turn that the service runs.
        # Swapping the service's own turn only exhausts the checker budget.
        at = text.index('burst V S lit', text.index('service V S lit'))
        change(src / 'BankTurnService.form', text[at:], text[at:].replace('portA portB', 'portB portA', 1))
        run(src, self.compiler, '--check', 'BankTurnService.form',
            bad='declaration bankTurnService failed type checking')
        # Both roots read one statement, so weakening it breaks the proof of it.
        for goal, premise, root, law in [
            ('BankServiceGoal.form', '    TReflexive S peer -> ', 'BankService.form', 'bankService'),
            ('BankBurstGoalDefs.form', '    (drop :', 'BankBurstRuns.form', 'bankBurstWorld')]:
            with self.subTest(goal=goal):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                text = (src / goal).read_text()
                self.assertEqual(text.count(premise), 1)
                if law == 'bankService':
                    text = text.replace(premise, '    ')
                else:
                    start = text.index(premise)
                    text = text[:start].rstrip('\n') + text[text.index(', Z) -> Z', start):]
                (src / goal).write_text(text)
                run(src, self.compiler, '--check', goal)
                run(src, self.compiler, '--check', root,
                    bad=f'declaration {law} failed type checking')

    def test_side_pumps_need_their_premises(self):
        ports = 'portA portB outA errA outB errB who'
        far = '    (forall (q off v : V), slot q -> BGPlain V lit off -> forall (s : S), other s (poke (plus q off) v s)) ->\n'
        spec, defs = 'BankSideGoal.form', 'BankSideGoalDefs.form'
        for name, source, old, new, law in [
            ('queues', spec, f'sys {ports})\n', 'sys portA portB outB errB outA errA who)\n', 'bankSidePort'),
            ('apart', spec, f'    BGApart V (BLApart V S view poke) lit plus same state {ports} ->\n', '', 'bankSidePort'),
            ('direction', spec, f'peer own {ports}) ->\n    BSPort', f'own peer {ports}) ->\n    BSPort', 'bankSidePort'),
            ('foreign', defs, far, '', 'bgSidePrivate'),
            ('closed output', defs, 'less h (lit bdtCapacity) ->\n      open q (call f', 'less h (lit bdtCapacity) ->\n      open a (call f', 'bgSidePrivate'),
            ('closed input', defs, 'open a (shut a z)', 'open b (shut b z)', 'bgSidePrivate'),
            ('stream', defs, 'C ao (lit bdtOne)', 'C ao (lit bdtFour)', 'bgSidePrivate')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', 'BankSideGoal.form')
                run(src, self.compiler, '--check', 'BankSideRuns.form',
                    bad=f'declaration {law} failed type checking')

    def test_requests_need_their_plan_and_premises(self):
        plan, goal, runs = 'BankRequestFlow.form', 'BankRequestGoalDefs.form', 'BankRequestRuns.form'
        turn, service = 'BankTurnGoalDefs.form', 'BankTurnService.form'
        volume = ('(same cmd (lit 0xf1200000) -> BVCWorld V S lit plus (bxGet V S plus view) '
                  '(bxPut V S plus poke) disk same less mine other stable volA volB who '
                  '(plus base (lit 0x3b7000))) -> ')
        for name, source, old, new, root, law in [
            ('pre-newc device', plan, '(lit bankDeviceOffset)', '(lit 0x3b6000)', runs, 'bhRoute'),
            ('pre-root device', plan, '(lit bankDeviceOffset)', '(lit 0x3b5000)', runs, 'bhRoute'),
            ('pre-burst device', plan, '(lit bankDeviceOffset)', '(lit 0x334000)', runs, 'bhRoute'),
            ('common device', plan, '(lit bankDeviceOffset)', '(lit 0x333000)', runs, 'bhRoute'),
            ('pre-stamp device', plan, '(lit bankDeviceOffset)', '(lit 0x332000)', runs, 'bhRoute'),
            ('previous device', plan, '(lit bankDeviceOffset)', '(lit 0x32f000)', runs, 'bhRoute'),
            ('pre-high device', plan, '(lit bankDeviceOffset)', '(lit 0x32e000)', runs, 'bhRoute'),
            ('pre-SMP device', plan, '(lit bankDeviceOffset)', '(lit 0x2f6000)', runs, 'bhRoute'),
            ('relocated', plan, '(lit bankDeviceOffset)', '(lit 0x2e8000)', runs, 'bhRoute'),
            ('record', plan, '(plus base (lit bankDeviceOffset))', 'base', runs, 'bhRoute'),
            ('account', plan, '(volume owner (plus', '(volume base (plus', runs, 'bhRoute'),
            ('mailbox', plan, '(data owner base cmd', '(data owner owner cmd', runs, 'bhRoute'),
            ('route', plan, 'eq cmd (lit 0xf1200000) (volume', 'eq cmd cmd (volume', runs, 'bhRoute'),
            ('input', goal, 'C a (lit bdtZero)) -> (same who (lit bdtOne) -> C b (lit bdtThree))',
             'C a (lit bdtThree)) -> (same who (lit bdtOne) -> C b (lit bdtZero))', runs, 'bhRequestPrivate'),
            ('volume', goal, volume, '', runs, 'bhRequestPrivate'),
            ('closed read', goal, 'open x (sys i (plus box eight)', 'open base (sys i (plus box eight)', runs, 'bhRequestPrivate'),
            ('closed poll', goal, 'open x (tThen V S (bxPut V S plus poke box z (bor i',
             'open i (tThen V S (bxPut V S plus poke box z (bor i', runs, 'bhRequestPrivate'),
            ('closed query', goal, 'open x (tThen V S (bxPut V S plus poke box z z)',
             'open i (tThen V S (bxPut V S plus poke box z z)', runs, 'bhRequestPrivate'),
            ('foreign', turn, 'port -> (PortNot (same who watch) -> calm) -> Z',
             'port -> Z', service, 'bgRestLift')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                if name == 'volume':
                    # Drop the premise from the proof too. Otherwise the shifted
                    # binders exhaust the budget instead of being refuted.
                    change(src / runs, ' (vault : ' + volume.removeprefix('(').removesuffix(' -> '), '')
                    change(src / runs, '(vault yes)', 'header')
                if name.startswith('closed '):
                    # The proof names each premise, so it states the same change.
                    change(src / runs, old, new)
                run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', root,
                    bad=f'declaration {law} failed type checking')

    def test_request_answers_need_their_plans(self):
        mail, volume, goal = 'BankIOFlow.form', 'BankVolumeCore.form', 'BankAnswerGoal.form'
        both = 'BSAnd (BSIdent V bad u -> BSIdent V bad v) (BSIdent V bad v -> BSIdent V bad u)'
        data, disk = ('BankAnswerData.form', 'baMessage'), ('BankAnswerData.form', 'baVolume')
        fixed = '(BSIdent V (view t (plus state field)) addr)'
        turn = ('BankTurnService.form', 'baKnown')
        full, peer = ('BankAnswerRequest.form', 'bankAnswerRoot'), ('BankAnswerPeer.form', 'baEqual')
        for name, source, old, new, (root, law) in [
            ('taken value', mail, '(fun (ignored : V) => done)) bad;', '(fun (ignored : V) => done)) (ret ok);', data),
            ('pump value', mail, 'pump owner (fun (ignored : V) => done)', 'pump owner ret', data),
            ('resume', mail, 'let done := ret z;', 'let done := ret one;', data),
            ('refuse', mail, 'let bad := ret (lit 0x101);\n  let done := ret z;',
             'let bad := ret (lit 0x102);\n  let done := ret z;', data),
            ('disk value', volume, 'rc (ret (lit 0x0))', 'rc (ret rc)', disk),
            ('disk refuse', volume, 'let bad := ret (lit 0x101);', 'let bad := ret owner;', disk),
            ('one answer', goal, '  forall (Z : Prop), (BSIdent V zero v -> Z) -> (BSIdent V bad v -> Z) -> Z',
             '  BSIdent V zero v', full),
            ('base in one run', 'BankBase.form', fixed, '(BSIdent V (view s (plus state field)) addr)', turn),
            ('base word', 'BankBase.form', fixed, '(BSIdent V (view t (plus field state)) addr)', turn),
            ('one way', goal, both, 'BSAnd (BSIdent V bad u -> BSIdent V bad v) (BSIdent V bad u -> BSIdent V bad v)', peer),
            ('no premise', goal, both, 'BSAnd (BSIdent V u u) (BSIdent V v v)', peer)]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', root,
                    bad=f'declaration {law} failed type checking')

    def test_running_accounts_reject_stale_device_records(self):
        # mdAskLit keeps bits 0..6 and 15. 0x3b6000, 0x3b5000, 0x334000 and 0x2f6000 alias
        # 0x3b7000 in this quotient. Pin the complete addresses at
        # the premise, implementation and both model sites independently.
        for source, prefix, count in [
            ('BankAcceptGoal', 'APRecord V lit same less val (plus base (lit ', 1),
            ('BankAcceptRoot', 'let box := plus base (lit ', 1),
            ('ModelAccept', 'val (mdPlus (mdAskLit 0x0) (mdAskLit ', 2),
        ]:
            with self.subTest(source=source):
                text = (self.src / (source + '.form')).read_text()
                self.assertEqual(text.count(prefix + '0x3b7000)'), count)
                for stale in ('0x3b6000', '0x3b5000', '0x334000', '0x333000', '0x332000', '0x32f000', '0x32e000', '0x2f6000', '0x2e8000'):
                    self.assertNotIn(prefix + stale + ')', text)

    def test_running_accounts_answer_well_formed_requests(self):
        need, needs = 'BankAcceptNeeds.form', 'BankAcceptNeedsDefs.form'
        port, drive = 'PortFlow.form', 'PortDriveFlow.form'
        start = [('BankAcceptInitA', 'alInitA'), ('BankAcceptInitB', 'alInitB')]
        # The fault can be rejected in a lemma that the turn is built from.
        cycle, flush = [('BankAcceptTurn', 'alCycle')], [('BankAcceptTurn', 'alFlush')]
        for name, source, old, new, roots in [
            ('phase needed', need, 'same (val acc (lit 0x0)) (lit 0x1)',
             'same (val acc (lit 0x0)) (lit 0x2)', None),
            ('message cap', needs, 'PortNot (less (lit 0x4000) n)', 'PortNot (less (lit 0x8000) n)', None),
            ('stderr not armed A', port, 'arm ao (arm ae (arm bo', 'arm ao (arm ao (arm bo', start),
            ('stderr not armed B', port, '(arm be (arm a', '(arm bo (arm a', start),
            ('armed as closed', port, 'write64 handle z one r', 'write64 handle z (lit 0x2) r', start),
            ('refusal reports success', port, 'let bad := ret z;\n  let arm', 'let bad := ret one;\n  let arm', start),
            ('finish while running', drive, '(eq phase one ok drain)', '(eq phase one drain ok)', cycle),
            ('closed before the fault', drive,
             'let fail := write64 account (lit 0x10) one (close account account input',
             'let fail := write64 account (lit 0x10) z (close account account input', cycle),
            ('flush closes the queue', drive, 'write64 queue (lit 0x10) (sat used rc) ok',
             'write64 queue z (sat used rc) ok', flush),
            ('peer pump uses the wrong queue', port, '(cycle b bo be (lit 0x3)',
             '(cycle b ao be (lit 0x3)', [('BankAcceptMemoryA', 'alPumpA')])]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', source)
                if roots is None:
                    rejected = []
                    for root in ('BankAcceptPortRoot', 'BankAcceptPutRoot', 'BankAcceptMailboxRoot',
                                 'BankAcceptVolumeRoot', 'BankAcceptRoot'):
                        result = subprocess.run([self.compiler, '--check', root + '.form'], cwd=src, timeout=40,
                                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                        rejected.append(result.returncode > 0 and b'failed type checking' in result.stdout)
                    self.assertTrue(any(rejected))
                else:
                    for root, law in roots:
                        run(src, self.compiler, '--check', root + '.form',
                            bad=f'declaration {law} failed type checking')

    def test_guest_requests_stay_bounded(self):
        for name, source, plan, old, new, root in [
            ('origin reservation', 'VolumeReadFlow.form', 'PVMMap', 'alloc (lit 0x10000)',
             'alloc (lit 0x8000)', 'GuestOpLaw.form'),
            ('origin flag', 'VolumeReadFlow.form', 'PVMMap', '(lit 0x60) (fun (flag',
             '(lit 0x68) (fun (flag', 'GuestOpLaw.form'),
            ('mount op', 'VolumeReadFlow.form', 'PVM', 'cdevVolume one z z z z',
             'cdevVolume z z z z z', 'GuestOpLaw.form'),
            ('mount origin reset', 'VolumeReadFlow.form', 'PVM', 'let bad := write64 nsOrigins',
             'let bad := write64 volumeLive', 'GuestOpLaw.form'),
            ('map readiness', 'VolumeReadFlow.form', 'PVM', 'cvmMap (fun (ok : V) => eq ok z bad',
             'cvmMap (fun (ok : V) => eq ok one bad', 'GuestOpLaw.form'),
            ('sync op', 'VolumeWriteFlow.form', 'PVS3', 'cdevVolume (lit 0x3)',
             'cdevVolume (lit 0x0)', 'GuestOpLaw.form'),
            ('finish op', 'VolumeWriteFlow.form', 'PVF', 'cdevVolume (lit 0x5)',
             'cdevVolume (lit 0x0)', 'GuestOpLaw.form'),
            ('volume op', 'DeviceFlow.form', 'P_devIO', 'lt (lit 0x5) op none request',
             'lt (lit 0x6) op none request', 'GuestVolumeLaw.form'),
            ('volume size', 'DeviceFlow.form', 'P_devIO', 'lt (lit 0x4000) n bad',
             'lt (lit 0x4001) n bad', 'GuestVolumeLaw.form'),
            ('record op', 'DeviceFlow.form', 'JDIOh', 'slot (lit 0x8) op',
             'slot (lit 0x8) a', 'GuestRecordLaw.form'),
            ('record size', 'DeviceFlow.form', 'JDIOh', 'slot (lit 0x28) (wrap',
             'slot (lit 0x20) (wrap', 'GuestRecordLaw.form'),
            ('data route op', 'PvRoutePlan.form', 'PvBytes', 'eq op (lit 0x2) (lit 0x4) (source pick)',
             'eq op z (lit 0x4) (source pick)', 'GuestBytesRecord.form'),
            ('data route argument', 'PvRoutePlan.form', 'PvBytes', 'monitor op off b n buf ret',
             'monitor n off b n buf ret', 'GuestBytesRecord.form'),
            ('control route argument', 'PvRoutePlan.form', 'PvRoute', 'monitor op a b n buf ret',
             'monitor a a b n buf ret', 'GuestRouteRecord.form'),
            ('message tag', 'AdapterFlow.form', 'P_emitBytes', 'slot z tag', 'slot z count', 'GuestMessageLaw.form'),
            ('message size', 'AdapterFlow.form', 'P_emitBytes', 'slot (lit 0x1) count',
             'slot (lit 0x1) tag', 'GuestMessageLaw.form'),
            ('row op', 'PvRoutePlan.form', 'PvBytes', '(lit 0x2) (lit 0x4) (source',
             '(lit 0x2) (lit 0x3) (source', 'GuestRowLaw.form'),
            ('row buffer', 'PvRoutePlan.form', 'PvBytes', 'eq buf z fail route', 'route', 'GuestRowLaw.form'),
            ('output size', 'FileIOFlow.form', 'LJFTs', 'lt (lit 0x4000) count',
             'lt (lit 0x4001) count', 'GuestOutputLaw.form'),
            ('output channel', 'FileIOFlow.form', 'LJFTs', 'eq allowed z unsupported',
             'eq allowed z done', 'GuestOutputLaw.form'),
            ('pipe size', 'PipeFlow.form', 'JPMs', 'pipeMin n28 (lit 0x4000)',
             'pipeMin n28 (lit 0x4001)', 'GuestPipeLaw.form'),
            ('pipe clip', 'PipeFlow.form', 'JPMs', 'emitBytes y66 data n69',
             'emitBytes y66 data n28', 'GuestPipeLaw.form'),
            ('pipe tag', 'PipeFlow.form', 'JPMs', 'emitBytes y66 data n69',
             'emitBytes n69 data n69', 'GuestPipeAccepted.form'),
            ('channel mask', 'PolicyFlow.form', 'PPC', 'PolicyBit 0x6',
             'PolicyBit 0xe', 'GuestTagLaw.form')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                text = (src / source).read_text()
                start = text.index('def ' + plan + ' ')
                end = text.find('\ndef ', start + 5)
                end = len(text) if end < 0 else end
                self.assertEqual(text.count(old, start, end), 1)
                (src / source).write_text(text[:start] + text[start:end].replace(old, new) + text[end:])
                run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', root, bad='failed type checking')

    def test_malformed_requests_stay_private(self):
        flow = 'BankIOFlow.form'
        for name, source, old, new, root, law in [
            ('zero tag sent', flow, 'eq tag z bad (lt two tag',
             'eq tag z (emit owner tag box one ack) (lt two tag', 'BankBadMail', 'bankBadMail'),
            ('tag limit', flow, 'lt two tag bad', 'lt (lit 0x3) tag bad', 'BankBadMail', 'bankBadMail'),
            ('message size', flow, 'lt (lit 0x4000) n bad', 'lt (lit 0x8000) n bad', 'BankBadMail', 'bankBadMail'),
            ('kinds of the wrong account', 'BankBadEnv.form', '(kindsL q j cmd who', '(kindsR q j cmd who',
             'BankBadEnv', 'bmEnv'),
            ('accounts swapped', 'BankBadManned.form', 'ta tb ao ae bo be who addr cmd s t)\n    (s t',
             'tb ta ao ae bo be who addr cmd s t)\n    (s t', 'BankBadManned', 'bmMannedCalm')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                if source == flow:
                    run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', root + '.form', bad=f'declaration {law} failed type checking')

    def test_overlapping_words_are_not_apart(self):
        for name, source, old, new, law in [
            ('one shared byte', 'BankLapBytes.form', 'PortNot (BSIdent V (at q i) (at p j))) :\n    BLMiss',
             'PortNot (BSIdent V (at q i) (at p i))) :\n    BLMiss', 'blbMiss'),
            ('neighbours', 'ModelLapBytes.form', 'lpSee lpPut (lpWord mdOff mdOff) (lpWord mdOn mdOff) :=',
             'lpSee lpPut (lpWord mdOff mdOff) (lpWord mdOff mdOn) :=', 'lpBytesFar')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', source, bad=f'declaration {law} failed type checking')

    def test_queue_stores_end_before_the_next_symbol(self):
        table = (self.stage / 'form-kernel.nm').read_text()
        for ordinal, name in enumerate(('portAErr', 'portBOut', 'portBErr', 'bankState'), 1):
            with self.subTest(symbol=name):
                line = re.search(rf'^[a-f0-9]+ B {name}$', table, re.M)[0]
                previous = ('portAOut', 'portAErr', 'portBOut', 'portBErr')[ordinal - 1]
                base = int(re.search(rf'^([a-f0-9]+) B {previous}$', table, re.M)[1], 16)
                # One byte too close: the last masked store would reach it.
                self.quote(symbols=(line, f'{base + 0x40001e:016x} B {name}'), bad='queue reach')

    def test_mount_leaves_the_mailbox_bases(self):
        plan, held = 'BankMapCore.form', 'BankMountHold.form'
        last = '(write64 state (lit 0x10) a (ret one))'
        for name, source, old, new, law in [
            ('same base twice', plan, '(write64 state (lit 0x18) b (', '(write64 state (lit 0x18) a (', 'bmMountPlan'),
            ('second base elsewhere', plan, '(write64 state (lit 0x18) b (', '(write64 state (lit 0x38) b (', 'bmMountPlan'),
            ('first base is the peer', plan, last, '(write64 state (lit 0x10) b (ret one))', 'bmMountPlan'),
            ('first base missing', plan, last, '(ret one)', 'bmMountPlan'),
            ('overwritten base', plan, '(write64 state (lit 0x20) limit', '(write64 state (lit 0x18) limit', 'bmMountPlan'),
            ('separation', held, '((apart (plus state (lit 0x20)) (plus state (lit 0x18))) ->\n    (apart (plus state (lit 0x28))',
             '((apart (plus state (lit 0x20)) (plus state (lit 0x18))) ->\n    (apart (plus state (lit 0x38))', 'bmPublish')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', source,
                    **({'bad': f'declaration {law} failed type checking'} if source == held else {}))
                run(src, self.compiler, '--check', held,
                    bad=f'declaration {law} failed type checking')

    def test_service_premises_have_a_model(self):
        run(self.src, self.compiler, '--check', 'ModelApply.form')
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        change(src / 'BankTurnServiceGoal.form', 'PortNot (same (lit bsBad) (lit bsZero)) ->',
               'same (lit bsBad) (lit bsZero) ->')
        run(src, self.compiler, '--check', 'ModelApply.form',
            bad='declaration mdApply failed type checking')
        # Why BABase is stated of `seen`: the watched relation can be reflexive,
        # and then fixing a word that a store can change makes all values equal.
        (src / 'ReflClash.form').write_text(REFLEXIVE_CLASH)
        log = run(src, self.compiler, '--check', 'ReflClash.form')
        self.assertIn('checked reflClash by term\n', log + '\n')

    def test_paired_facts_stay_paired(self):
        seen, goal, hold = 'BankSeen.form', 'BankBurstGoal.form', 'BankBaseHold.form'
        paired = '(BWMeta V S lit plus view state seen) own peer issue ->'
        for name, source, old, new, root, law in [
            ('port need not keep the pair', seen, '(walk s t n u a v b l r)', 'n', seen, 'bwPort'),
            ('pair dropped from the burst', goal, paired,
             '(BXMeta V S view (plus state (lit 0x48)) (plus state (lit bsEight)) (BYKeep V lit plus state)) own peer issue ->',
             'BankBurstRuns.form', 'bankBurstWorld')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', root,
                    bad=f'declaration {law} failed type checking')
        run(self.src, self.compiler, '--check', hold)

    def test_port_steps_need_their_plans(self):
        drive, take, count = 'PortDriveFlow.form', 'PortReceiveFlow.form', 'PortCountFlow.form'
        mark = '(write64 handle z (lit 0x2) close)'
        for name, source, old, new, law in [
            ('flush phase', drive, 'eq phase one (read64 queue (lit 0x8)', 'eq phase z (read64 queue (lit 0x8)', 'bankFlushStep'),
            ('flush length', drive, '(send used head room)', '(send used head cap)', 'bankFlushStep'),
            ('close phase', drive, 'eq phase one ' + mark, 'eq phase z ' + mark, 'bankCloseStep'),
            ('close unmarked', drive, mark, 'close', 'bankCloseStep'),
            ('close reopens', drive, mark, '(write64 handle z one close)', 'bankCloseStep'),
            ('take phase', take, 'eq phase one request bad', 'eq phase z request bad', 'bankTakeStep'),
            ('take length', take, '(plus mailbox (lit 0x8)) n z z', '(plus mailbox (lit 0x8)) one z z', 'bankTakeStep'),
            ('query phase', count, 'eq live one clean bad', 'eq live z clean bad', 'bankBytesStep'),
            ('query place', count, '(lit 0x541b) box', '(lit 0x541b) account', 'bankBytesStep')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', 'BankStep.form',
                    bad=f'declaration {law} failed type checking')

    def test_volume_changes_need_their_plans_and_premises(self):
        plan, stage, engine = 'VaultFlow.form', 'BankStageGoal.form', 'BankEngineGoal.form'
        start, publish = ('BankStart.form', 'bankStartFlow'), ('BankPublish.form', 'bankPublishFlow')
        total, joined = ('BankSumRuns.form', 'bankSumPrivate'), ('BankEngine.form', 'bankEngineWorld')
        account = ('BankEngineRuns.form', 'bankEngineVolume')
        for name, source, old, new, (root, law) in [
            ('close old', plan, 'read64 s (lit 0x28) (fun (fd3', 'read64 s (lit 0x10) (fun (fd3', start),
            ('unlink', plan, 'runSys dir volPending (lit 0x0) (lit 0x0) (lit 0x107)',
             'runSys dir dir (lit 0x0) (lit 0x0) (lit 0x107)', start),
            ('sum word', plan, '(lit 0x10) h1', '(lit 0x10) size', publish),
            ('header file', plan, 'runSys fd volHeader', 'runSys dir volHeader', publish),
            ('rename', plan, 'runSys dir volPending dir volImage', 'runSys dir volImage dir volPending', publish),
            ('close published', plan, 'runSys old17', 'runSys fd', publish),
            ('sum place', plan, 'read8 p (lit 0x0) (fun (c2', 'read8 h (lit 0x0) (fun (c2', total),
            ('sum step', plan, '(plus p (lit 0x1)) (sat n (lit 0x1))', '(plus p (lit 0x2)) (sat n (lit 0x1))', total),
            ('entered file', stage, '(bkoFill V S lit plus poke rec g t)', '(bkoFill V S lit plus poke rec e t)', start),
            ('settled file', stage, '(bkoSettle V S lit plus poke rec g size t)', '(bkoSettle V S lit plus poke rec e size t)', publish),
            ('payload', engine, '(lit 0x4000) n) -> span buf n', '(lit 0x2000) n) -> span buf n', joined),
            ('name', engine, 'other stable pend rec gap held ->', 'other stable image rec gap held ->', joined),
            ('record', engine, 'BVCRecord V lit same volA volB who s ->', 'BVCRecord V lit same volB volA who s ->', account)]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', root,
                    bad=f'declaration {law} failed type checking')

    def test_volume_command_needs_its_plan_and_premises(self):
        plan, goal = 'BankVolumeCore.form', 'BankVolumeGoal.form'
        for name, source, old, new in [
            ('left', plan, '(request bankVolumeA)', '(request bankVolumeB)'),
            ('right', plan, '(request bankVolumeB)', '(request bankVolumeA)'),
            ('operation', plan, '(lt (lit 0x5) op bad', '(lt (lit 0x6) op bad'),
            ('reply', plan, 'write64 buf (lit 0x28) rc', 'write64 buf (lit 0x30) rc'),
            ('payload', plan, '(plus buf (lit 0x30))', 'buf'),
            ('record', goal, 'BVCRecord V lit same volA volB who s -> PortNot',
             'BVCRecord V lit same volB volA who s -> PortNot')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', 'BankVolumePrivate.form',
                    bad='declaration bankVolumePrivate failed type checking')

    def test_disk_request_needs_its_plan_and_premises(self):
        plan, goal = 'VaultFlow.form', 'BankDiskGoal.form'
        proof, joined = 'BankDiskPrivate.form', 'BankDiskRuns.form'
        for name, source, old, new, root, law in [
            ('descriptor', plan, 'read64 volState (lit 0x10) (fun (fd24 : V)',
             'read64 volState (lit 0x28) (fun (fd24 : V)', proof, 'bankDiskPrivate'),
            ('length', plan, 'runSys fd24 buf n', 'runSys fd24 buf size7', proof, 'bankDiskPrivate'),
            ('place', plan, 'runSys fd37 buf n (plus a (lit 0x18))', 'runSys fd37 buf n a', proof, 'bankDiskPrivate'),
            ('room', plan, 'lt (sat (lit 0x4000000) a) n', 'lt (sat (lit 0x4000000) n) a', proof, 'bankDiskPrivate'),
            ('directory', plan, 'volBegin volState dir6', 'volBegin volState size7', proof, 'bankDiskPrivate'),
            ('failed', plan, 'eq t1 (lit 0x1) (eq b', 'eq t1 (lit 0x2) (eq b', proof, 'bankDiskPrivate'),
            ('staged', plan, 'eq t31 (lit 0x1)', 'eq t31 (lit 0x0)', proof, 'bankDiskPrivate'),
            ('unstaged', plan, 'eq t49 (lit 0x1)', 'eq t49 (lit 0x0)', proof, 'bankDiskPrivate'),
            ('published', plan, 'lt a size7 (lt', 'lt size7 a (lt', proof, 'bankDiskPrivate'),
            ('record', goal, 'BVCRecord V lit same volA volB who s', 'BVCRecord V lit same volB volA who s',
             joined, 'bankDiskVolume')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', root,
                    bad=f'declaration {law} failed type checking')

    def test_seed_needs_its_plan_and_premises(self):
        plan, state = 'BankCpuFlow.form', 'BankSeedState.form'
        for name, source, old, new, root, law in [
            ('word', plan, 'let ready := write64 s (lit 0x48) one (ret one)',
             'let ready := write64 s (lit 0x8) one (ret one)', state, 'bankSeedPair'),
            ('pre-newc globals', plan, 'copy blank (plus a (lit 0x181000))',
             'copy blank (plus a (lit 0x180000))', state, 'bankSeedPair'),
            ('pre-newc arena', plan, 'let low := lit 0x1cc000',
             'let low := lit 0x1cb000', state, 'bankSeedPair'),
            ('pre-newc extent', plan, 'base (lit 0x234000)',
             'base (lit 0x235000)', state, 'bankSeedPair'),
            ('pre-root globals', plan, 'copy blank (plus a (lit 0x181000))',
             'copy blank (plus a (lit 0x17f000))', state, 'bankSeedPair'),
            ('pre-root arena', plan, 'let low := lit 0x1cc000',
             'let low := lit 0x1ca000', state, 'bankSeedPair'),
            ('pre-root extent', plan, 'base (lit 0x234000)',
             'base (lit 0x236000)', state, 'bankSeedPair'),
            ('pre-stamp globals', plan, 'copy blank (plus a (lit 0x181000))',
             'copy blank (plus a (lit 0x17e000))', state, 'bankSeedPair'),
            ('pre-stamp arena', plan, 'let low := lit 0x1cc000',
             'let low := lit 0x1c9000', state, 'bankSeedPair'),
            ('pre-stamp extent', plan, 'base (lit 0x234000)',
             'base (lit 0x237000)', state, 'bankSeedPair'),
            ('previous globals', plan, 'copy blank (plus a (lit 0x181000))',
             'copy blank (plus a (lit 0x17c000))', state, 'bankSeedPair'),
            ('previous arena', plan, 'let low := lit 0x1cc000',
             'let low := lit 0x1c7000', state, 'bankSeedPair'),
            ('previous extent', plan, 'base (lit 0x234000)',
             'base (lit 0x239000)', state, 'bankSeedPair'),
            ('pre-high globals', plan, 'copy blank (plus a (lit 0x181000))',
             'copy blank (plus a (lit 0x17b000))', state, 'bankSeedPair'),
            ('pre-high arena', plan, 'let low := lit 0x1cc000',
             'let low := lit 0x1c6000', state, 'bankSeedPair'),
            ('pre-high extent', plan, 'base (lit 0x234000)',
             'base (lit 0x23a000)', state, 'bankSeedPair'),
            ('globals', plan, 'copy blank (plus a (lit 0x181000))',
             'copy blank (plus a (lit 0x16d000))', state, 'bankSeedPair'),
            ('arena', plan, 'let low := lit 0x1cc000',
             'let low := lit 0x1b8000', state, 'bankSeedPair'),
            ('extent', plan, 'base (lit 0x234000)',
             'base (lit 0x248000)', state, 'bankSeedPair'),
            ('peer', plan, 'copy blank (plus a (lit 0x181000))',
             'copy blank (plus b (lit 0x181000))', state, 'bankSeedPair'),
            ('length', plan, '(sat endp limit) (fun (x : V) => selectors)',
             'top (fun (x : V) => selectors)', state, 'bankSeedPair'),
            ('stop', plan, 'stop cpu run regs (check one (read64 base z image))',
             'stop cpu run regs (fun (rc : V) => read64 base z image)', state, 'bankSeedPair'),
            ('root', 'BankTurnService.form', '(seeds V S lit', '(sides V S lit',
             'BankTurnService.form', 'bankTurnService')]:
            with self.subTest(name=name):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / source, old, new)
                if source == plan:
                    run(src, self.compiler, '--check', source)
                run(src, self.compiler, '--check', root,
                    bad=f'declaration {law} failed type checking')

    def quote(self, edits=(), symbols=None, lengths=None, *, bad=None):
        root = self.fresh()
        for name in ('BankImage', 'BankMailbox', 'BankCutFlow', 'PortWord', 'BankCapacity', 'TenantTransferFlow', 'Words', 'BinNatLeaf', 'Native',
                     'TsoLogic', 'Equality',
                     'BankRing'):
            shutil.copyfile(self.src / (name + '.form'), root / (name + '.form'))
        inputs = []
        for name in IMAGES:
            inputs.extend((name + '.hex', name + '.nm'))
            image = bytearray((self.dir / name).read_bytes())
            for target, offset in edits:
                if target == name:
                    image[offset] ^= 1
            (root / (name + '.hex')).write_text(run(root, 'od', '-An', '-v', '-tx1', data=image))
            shutil.copyfile(self.stage / (name + '.nm'), root / (name + '.nm'))
        shutil.copyfile(self.stage / 'spaces', root / 'spaces')
        if symbols:
            change(root / 'form-kernel.nm', *symbols)
        if lengths:
            change(root / 'spaces', *lengths)
        text = run(root, 'awk', '-v', 'layout=Storage.form', '-f', self.src / 'bank-quote.awk',
                   *inputs, 'spaces', bad=bad)
        (root / 'Linked.form').write_text(text)
        return root

    def test_machine_contracts(self):
        base = self.quote()
        run(base, self.compiler, '--check', 'Linked.form')
        run(base, self.compiler, '--check', 'Storage.form')
        # Each saved link in the launcher's plan must be the linked guest's.
        # Retain the former scheduler frame and stack limits as controls.
        for old, new in [('0x1cbec0', '0x1caec0'), ('0x1cc000', '0x1cb000'),
                         ('0x120a81', '0x1209c8'), ('0x120e9b', '0x120de2'),
                         ('0x120a81', '0x120909'), ('0x120e9b', '0x120d23'),
                         ('0x1cbf40', '0x1caf40'),
                         ('0x1cbec0', '0x1c9ec0'), ('0x1cc000', '0x1ca000'),
                         ('0x1cbec0', '0x1c6ec0'),
                         ('0x120a81', '0x120780'), ('0x120e9b', '0x120b9a'),
                         ('0x120a81', '0x12072b'), ('0x120e9b', '0x120b45'),
                         ('0x1cbf40', '0x1cbf50'), ('0x1cc000', '0x1c7000'), ('0x101780', '0x1004bd'),
                         ('(lit 0x38) (lit 0x1cbec0)', '(lit 0x30) (lit 0x1cbec0)')]:
            with self.subTest(link=old, stale=new):
                stale = self.fresh() / 'src'
                shutil.copytree(base, stale)
                change(stale / 'BankCutFlow.form', f'{old}', f'{new}')
                run(stale, self.compiler, '--check', 'BankCutFlow.form')
                run(stale, self.compiler, '--check', 'Linked.form',
                    bad='declaration biLinks failed type checking')
        host, guest, seal, pack = IMAGES
        blob = (self.dir / host).read_bytes()
        sibling = (self.dir / guest).read_bytes()
        reference = blob.index(sibling)
        self.quote([(host, reference + len(sibling) - 1)], bad='different embedded guest')
        self.quote([(host, 176 + 4)], bad='reference bounds')  # add X to the read-only LOAD
        # Supply named helper offsets from each artifact's independent nm
        # record. Always change actual linked text, never the input source.
        for name, sym, offset, law in [
            (host, '_start', 10, 'biRun'), (host, 'fk_1_bindOpen', 0, 'biBind'),
            (host, 'fk_3_vmMapHost', 0, 'biMap'), (host, 'fk_3_bankCopy', 3, 'biBank'),
            (host, 'fk_0_bankReference', 3, 'biBank'), (host, 'sealStart', 5, 'biSeal'),
            (host, 'packStart', 10, 'biPack'), (seal, '_start', 5, 'biStandaloneSeal'),
            (pack, 'fk_0_blockPipe', 1, 'biStandalonePack'),
        ]:
            with self.subTest(image=name, sym=sym):
                data = (self.dir / name).read_bytes()
                pos, addr = struct.unpack_from('<QQ', data, 120 + 8)
                table = (self.stage / (name + '.nm')).read_text()
                pc = int(re.search(r'^([a-f0-9]+) T ' + sym + '$', table, re.M)[1], 16)
                q = self.quote([(name, pos + pc - addr + offset)])
                run(q, self.compiler, '--check', 'Linked.form', bad=f'declaration {law} failed type checking')
        # A coordinated change in both images defeats a stand-alone equality
        # test. Require the independent call/frame and entry-point witnesses.
        table = (self.stage / (guest + '.nm')).read_text()
        pos, addr = struct.unpack_from('<II', sibling, 84 + 4)
        # Flip the high displacement byte of both forward and backward
        # rel32 calls in both copies. Equality alone cannot detect this.
        for sym, delta, law in [('fk_1_kernelTrap', 347 + 8, 'biChain'),
                                ('fk_1_taskHandoff', 131 + 8, 'biChain'),
                                ('fk_1_kernelTrap', 0, 'biChain'), ('bootSys', 0, 'biSyscall'),
                                ('fk_1_burstBytes', 2, 'biNeutral')]:
            with self.subTest(sym=sym):
                pc = int(re.search(r'^([a-f0-9]+) [Tt] ' + sym + '$', table, re.M)[1], 16)
                offset = pos + pc - addr + delta
                q = self.quote([(guest, offset), (host, reference + offset)])
                run(q, self.compiler, '--check', 'Linked.form', bad=f'declaration {law} failed type checking')

    def test_stale_mailbox(self):
        q = self.quote()
        log = run(q, self.compiler, '--check', 'Linked.form')
        self.assertIn('checked biRegions by term', log.splitlines())
        # Freeze the real guest receipt and move only the host plan one page.
        table = (self.stage / 'form-kernel.elf.nm').read_text()
        record = int(re.search(r'^([a-f0-9]+) B burstRecord$', table, re.M)[1], 16)
        change(q / 'BankMailbox.form', f'def bdtOffset : W64 := {record:#x}',
               f'def bdtOffset : W64 := {record + 4096:#x}')
        run(q, self.compiler, '--check', 'Linked.form', bad='declaration biRegions failed type checking')

    def test_stale_device_record(self):
        # Reject all historical vault offsets even when the procedure and
        # plan agree and the modified source closures have been repinned.
        for stale in ('0x3b6000', '0x3b5000', '0x334000', '0x333000', '0x332000', '0x32f000', '0x32e000', '0x2f6000', '0x2e8000'):
            with self.subTest(stale=stale):
                src = self.fresh() / 'src'
                shutil.copytree(self.src, src)
                change(src / 'BankIO.form', 'box = base + 0x3b7000', f'box = base + {stale}')
                change(src / 'BankMailbox.form', 'bankDeviceOffset : W64 := 0x3b7000',
                       f'bankDeviceOffset : W64 := {stale}')
                run(src, self.compiler, '--check', '--architecture', repin(src), 'BankIO.form',
                    bad='declaration bankRequestRoute failed type checking')
                q = self.quote()
                shutil.copyfile(src / 'BankMailbox.form', q / 'BankMailbox.form')
                run(q, self.compiler, '--check', 'Linked.form', bad='declaration biRegions failed type checking')

    def test_stale_volume_model(self):
        # mdLit keeps bits 0..6 and 13. 0x3b6000, 0x333000 and 0x2f6000 alias
        # 0x3b7000. Pin all spellings and mutate bit 13 for mdVolume.
        for module, count in (('ModelAsk', 1), ('ModelMail', 12), ('ModelSides', 4)):
            text = (self.src / (module + '.form')).read_text()
            self.assertEqual(text.count('mdLit 0x3b7000)'), count, module)
            self.assertNotIn('mdLit 0x3b6000', text, module)
            self.assertNotIn('mdLit 0x3b5000', text, module)
            self.assertNotIn('mdLit 0x334000', text, module)
            self.assertNotIn('mdLit 0x333000', text, module)
            self.assertNotIn('mdLit 0x332000', text, module)
            self.assertNotIn('mdLit 0x32f000', text, module)
            self.assertNotIn('mdLit 0x32e000', text, module)
            self.assertNotIn('mdLit 0x2f6000', text, module)
            self.assertNotIn('mdLit 0x2e8000', text, module)
        run(self.src, self.compiler, '--check', 'ModelMail.form')
        src = self.fresh() / 'src'
        shutil.copytree(self.src, src)
        change(src / 'ModelMail.form', 'let b := mdPlus base (mdLit 0x3b7000);',
               'let b := mdPlus base (mdLit 0x2e8000);')
        run(src, self.compiler, '--check', 'ModelMail.form', bad='declaration mdVolume failed type checking')

    def test_storage(self):
        q = self.quote(lengths=('space bankBlank 307200', 'space bankBlank 307199'))
        run(q, self.compiler, '--check', 'Linked.form', bad='declaration biSizes5 failed type checking')
        self.quote(lengths=('space bankBlank 307200', 'space bankBlank 307201'), bad='non-natural extent')
        table = (self.stage / 'form-kernel.nm').read_text()
        # The scratch pointer occupies reservation 2. Test its alignment
        # as well as the shifted reservation for the observation buffer.
        for name, ordinal in [('runScratchDir', 2), ('bankObserved', 48)]:
            with self.subTest(symbol=name):
                start = re.search(rf'^([a-f0-9]+) B {name}$', table, re.M)[1]
                after = f'{int(start, 16) + 1:016x}'
                q = self.quote(symbols=(f'{start} B {name}', f'{after} B {name}'))
                run(q, self.compiler, '--check', 'Storage.form',
                    bad=f'declaration bound{ordinal} failed type checking')
        # A corrupted slack witness also fails, even when all ELF symbols
        # have their correct values and the adapter has already succeeded.
        q = self.quote()
        change(q / 'Storage.form', 'bcFits ba1 bn1 bz1 bp1 bg1)', 'bcFits ba1 bn1 bz1 bp1 nz)')
        run(q, self.compiler, '--check', 'Storage.form', bad='bound1')


if __name__ == '__main__':
    if len(sys.argv) < 2:
        raise SystemExit('usage: python3 -IBS test_bank_admission.py PATH/TO/form-kernel [-v]')
    OUT = Path(sys.argv.pop(1)).resolve(strict=True).parent
    unittest.main()
