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
    ('SoloSelect', 'BanksProfile'): (
        ('(n 0x800) (n 0x0) (n 0x3)', '(n 0x800) (n 0x2) (n 0x3)', 'ssFirstChecked'),
        ('c1 v29 g14 ', 'c1 v29 g15 ', 'ssFirstChecked'),
        ('j4 (sat x1 (n 0x1)) (plus x2 (n 0x8)) x3 x4 x5 x6 x7 x8 (n 0x2)',
         'j4 (sat x1 (n 0x1)) (plus x2 (n 0x8)) x3 x4 x5 x6 x7 x8 (n 0x1)', 'ssStepChecked'),
        ('cap : j1 (sat x1 (n 0x1)) (plus x2 (n 0x8)) x3 x4 x5 x6 x7',
         'cap : j1 (sat x1 (n 0x1)) (plus x2 (n 0x8)) x3 x4 x5 (n 0x3) x7', 'ssStepChecked'),
        ('cap : eq x6 (n 0x0) (j1', 'cap : eq x6 (n 0x2) (j1', 'ssReselect'),
        ('(n 0xc00) (n 0x2) x7', '(n 0xc00) (n 0x1) x7', 'ssStepChecked'),
        ('j5 (sat x1 (n 0x1)) (plus x2 (n 0x8)) x3 x4 x5 x6 x7 x8 (band result',
         'j5 (sat x1 (n 0x1)) (plus x2 (n 0x8)) x3 x4 x5 (n 0x3) x7 x8 (band result', 'ssStepChecked'),
    ),
    ('SoloOption', 'BanksProfile'): (
        ('c7 count (fun (ok : V)', 'c5 count (fun (ok : V)', 'soloOptionChecked'),
        ('write64 g1 (n 0x10) value (ret (bor x3 (n 0x100)))',
         'write64 g1 (n 0x8) value (ret (bor x3 (n 0x100)))', 'soloOptionChecked'),
        ('write64 g1 (n 0x0) x4 (ret (bor x3 (n 0x200)))',
         'write64 g1 (n 0x18) x4 (ret (bor x3 (n 0x200)))', 'soloOptionChecked'),
        ('write64 g1 (n 0x8) value (ret (bor x3 (n 0x80)))',
         'write64 g9 (n 0x8) value (ret (bor x3 (n 0x80)))', 'soloOptionChecked'),
        ('c4 (n 0x0) (fun (ok : V) => eq ok (n 0x1) (ret (n 0x0)) (ret (n 0x2000)))',
         'c5 (n 0x0) (fun (ok : V) => eq ok (n 0x1) (ret (n 0x0)) (ret (n 0x2000)))', 'soloOptionChecked'),
    ),
    ('SoloOption', 'SoloOptionFlow'): (
        ('inputSelect ngAdd validPath ngPipe\n    runPolicy',
         'inputSelect ngPipe validPath ngAdd\n    runPolicy', 'soloOptionChecked'),
    ),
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


def quote(directory):
    # The profile contains the actual v2 lambda terms. Requote after each
    # change rather than checking a stale generated module.
    result = subprocess.run(['awk', '-f', 'solo-cuts.awk', 'BanksProfile.form'],
                            cwd=directory, capture_output=True, check=True)
    (directory / 'SoloSelectCuts.form').write_bytes(result.stdout)


def stage(directory):
    for line in (HERE / 'launcher.sha256').read_text().splitlines():
        digest, name = line.split()
        source = ROOT / name
        target = directory / source.name
        if source.suffix != '.form' and source.name != 'solo-cuts.awk':
            continue
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest or target.exists():
            raise ValueError(f'unreviewed or ambiguous input: {name}')
        target.write_bytes(data)
    if (directory / 'SoloSelectCuts.form').exists():
        raise ValueError('shadowed generated cuts')
    quote(directory)


def linkage(directory):
    path = directory / 'BanksProfile.form'
    profile = path.read_text()
    for old, new in [('runTcg runKvm runPair', 'runTcg runPair runKvm'),
                     ('inputSelect ngAdd validPath ngPipe', 'inputSelect ngPipe validPath ngAdd'),
                     ('cut runMain select count slot', 'cut runMain select slot count')]:
        if profile.count(old) != 1:
            raise AssertionError(('profile header', old))
        path.write_text(profile.replace(old, new))
        try:
            quote(directory)
        except subprocess.CalledProcessError as e:
            if e.returncode != 1:
                raise
        else:
            raise AssertionError(('accepted reordered v2 positions', old))
    path.write_text(profile)
    quote(directory)
    print('PASS: rejected 3 reordered v2 headers')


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
    linkage(directory)
    for (root, file), cases in CASES.items():
        path = directory / (file + '.form')
        before = path.read_text()
        for old, new, expected in cases:
            # IngressRead states a local law over the same call. Mutate its
            # matching uses too so only the independent effects proof fails.
            if not before.count(old) or (file != 'IngressRead' and before.count(old) != 1):
                raise AssertionError((file, old, before.count(old)))
            path.write_text(before.replace(old, new))
            if file == 'BanksProfile':
                quote(directory)
            result = check(root)
            if result.returncode != 1 or f'declaration {expected} failed type checking' not in result.stdout:
                raise AssertionError((file, old, expected, result.stdout[-500:]))
        path.write_text(before)
        if file == 'BanksProfile':
            quote(directory)
        print(f'PASS {root}: {len(cases)} rejected {file} mutations')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as work:
        exercise(Path(work))
