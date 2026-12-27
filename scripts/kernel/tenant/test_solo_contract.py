"""The single-account route proofs must reject drift even with valid source syntax."""

import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
# Mutate plans, not just pins. Require the specific failing declaration.
CASES = {
    ('SoloRoute', 'LaunchCutRunFlow'): (
        ('eq accel (lit 0x3) paired ordinary', 'eq accel accel paired ordinary', 'srProgramChecked'),
        ('launch dst base accel memory', 'launch dst base (lit 0x3) memory', 'srProgramChecked'),
        ('eq accel three (next (lit 0x7))', 'eq accel accel (next (lit 0x7))', 'srLaunchChecked'),
        ('eq accel (lit 0x3) (boot kernel', 'eq accel accel (boot kernel', 'srChildChecked'),
        ('eq accel two direct', 'eq (lit 0x3) two direct', 'srChildChecked'),
    ),
    ('SoloBoot', 'BankAcceptBootPlan'): (
        ('eq paired z next (read64 policy z', 'eq paired z (open one base (fun (rc : V) => next)) (read64 policy z',
         'soloBootCoreChecked'),
    ),
    ('SoloBoot', 'LaunchCutVmFlow'): (
        ('let single := read64 policy z', 'let single := read64 policy (lit 0x18)', 'soloBootCoreChecked'),
        ('volume p (fun (rc : V) => eq rc one create bad)', 'volume p (fun (rc : V) => eq rc one create create)',
         'soloBootCoreChecked'),
        ('eq paired z (peer kvm vm cpu len top', 'eq paired one (peer kvm vm cpu len top', 'soloSetupChecked'),
        ('let route := eq paired z (ordinary a)', 'let route := eq paired one (ordinary a)', 'lcLayoutChecked'),
    ),
    ('SoloBoot', 'VaultFlow'): (
        ('volOpenAt volState path (fun (rc : V) => ret rc)', 'volOpenAt path path (fun (rc : V) => ret rc)',
         'soloBootCoreChecked'),
    ),
    ('SoloBoot', 'SoloBootPeer'): (
        ('sys create loop policy cfg', 'sys create (fun (k v l n i : V) => loop k v l n (lit lc0x2)) policy cfg',
         'soloPeerChecked'),
    ),
    ('SoloBootPolicy', 'SoloBootPolicy'): (
        ('sys map dir slot v dst', 'sys map policy slot v dst', 'soloBootPolicyChecked'),
    ),
    ('SoloBootPolicy', 'LaunchRamFlow'): (
        ('map size (lit 0x22)', 'map size (lit 0x1)', 'soloBootPolicyChecked'),
    ),
    ('SoloBootPolicy', 'LaunchRamDispatch'): (
        ('read64 policy (lit 0x20) (fun (grant', 'read64 policy (lit 0x18) (fun (grant', 'lrPolicyChecked'),
    ),
    ('SoloBootPolicy', 'LaunchCutScratch'): (
        ('eq d z ok (sys d', 'eq d one ok (sys d', 'lcScratchChecked'),
    ),
    ('SoloJoin', 'SoloJoin'): (
        ('offers (P (boot kernel memory n basePack (lit lc0x0) ret))',
         'offers (P (boot kernel memory n basePack (lit lc0x1) ret))', 'soloJoinChecked'),
    ),
    ('SoloJoin', 'SoloJoinGrants'): (
        ('runBoot kernel (plus q (mul n two))', 'runBoot kernel (plus n (mul n two))', 'sjChild'),
    ),
    ('SoloPipe', 'IngressFlow'): (
        ('write32 p z (lit 0xffffffff)', 'write32 p z (lit 0x1)', 'soloPipeChecked'),
        ('(pipe op a b n buf give)', '(tcp op a b n buf give)', 'spRouted'),
        ('(ret (lit 0x0))\n    (allow text', '(allow text ret)\n    (allow text', 'spRefused'),
        ('write64 p (lit 0x10) (lit 0x2)', 'write64 p (lit 0x1) (lit 0x2)', 'spFed'),
        ('sys z (lit 0x3) z z (lit 0x48)', 'sys z (lit 0x3) z z (lit 0x29)', 'spOpened'),
        ('(poll z one z give)', '(poll one one z give)', 'spFed'),
    ),
    ('SoloPipe', 'IngressRead'): (
        ('dorunSys z buf c z z', 'dorunSys (lit 0x3) buf c z z', 'spTaken'),
        ('write64 g (lit 0x8) (sat m r)', 'write64 g (lit 0x2) (sat m r)', 'spTaken'),
    ),
    ('SoloPipe', 'EgressFlow'): (
        ('dorunSys ngPoll (lit 0x1) ms', 'dorunSys ngPoll (lit 0x2) ms', 'spPolled'),
    ),
}


def stage(directory):
    for line in (HERE / 'launcher.sha256').read_text().splitlines():
        digest, name = line.split()
        source = ROOT / name
        target = directory / source.name
        if source.suffix != '.form':
            continue
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest or target.exists():
            raise ValueError(f'unreviewed or ambiguous input: {name}')
        target.write_bytes(data)


def exercise(directory):
    def check(root):
        return subprocess.run([ROOT / 'form', '--check', directory / (root + '.form')],
                              cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, timeout=60)

    stage(directory)
    for root in sorted({key[0] for key in CASES}):
        result = check(root)
        receipt = f'checked {root[0].lower() + root[1:]}Checked by term'
        if result.returncode or receipt not in result.stdout.splitlines():
            raise AssertionError((root, result.stdout[-500:]))
    for (root, file), cases in CASES.items():
        path = directory / (file + '.form')
        before = path.read_text()
        for old, new, expected in cases:
            # IngressRead states a local law over the same call. Mutate its
            # matching uses too so only the independent effects proof fails.
            if not before.count(old) or (file != 'IngressRead' and before.count(old) != 1):
                raise AssertionError((file, old, before.count(old)))
            path.write_text(before.replace(old, new))
            result = check(root)
            if result.returncode != 1 or f'declaration {expected} failed type checking' not in result.stdout:
                raise AssertionError((file, old, expected, result.stdout[-500:]))
        path.write_text(before)
        print(f'PASS {root}: {len(cases)} rejected {file} mutations')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as work:
        exercise(Path(work))
