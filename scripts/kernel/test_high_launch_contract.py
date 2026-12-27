"""Repin isolated host flows. External procedures are signature-only zero stubs.

Use the launch manifest, not hand-copied procedures. No assembly or guest run.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def change(text, old, new):
    if text.count(old) != 1:
        raise AssertionError(('expected one mutation site', old))
    return text.replace(old, new)


def project(work, cli):
    def read(name):
        return (work / (name + '.form')).read_text()

    def proc(module, name):
        return re.search(r'(?ms)^proc ' + name + r' .*?^end$', read(module))[0] + '\n'

    profile = read('BanksProfile')
    run = read('Run')
    if cli:
        imports = 'import LaunchCutRunFlow\n'
        body = run[run.index('space runPolicy'):run.index('proc runNumber')]
        body += re.search(r'(?m)^string runFeed .*$', run)[0] + '\nspace packStdin 8\n'
        body += proc('Run', 'runMain') + proc('RunOptions', 'runOption')
        names = ('runMain', 'runOption')
    else:
        imports = 'import Virtual\nimport LaunchRamDispatch\nimport LaunchRamLaw\n'
        body = 'space runPolicy 40\nspace vmSlot 32\n'
        body += proc('Monitor', 'vmPolicy') + proc('Policy', 'vmExtra')
        names = ('vmPolicy', 'vmExtra')
    rows = []
    calls = set()
    for row in profile.splitlines():
        fields = row.split()
        if len(fields) < 2:
            continue
        if fields[0] in ('proc', 'flow', 'cut') and fields[1] in names:
            if fields[0] == 'proc':
                calls.update(fields[4:])
                # Only transitive effects change when replacing external calls.
                effects = '-wa--' if fields[1] == 'vmExtra' else 'rwa--'
                row = row.replace('/rwadm', '/' + effects)
            rows.append(row)
        elif not cli and fields[:2] in (['law', 'lrPolicyChecked'], ['law', 'lrExtraChecked']):
            rows.append(row)
    for name in sorted(calls.difference(names)):
        arity = int(re.search(r'(?m)^(?:proc|trust) ' + name + r' (\d+)' , profile)[1])
        body += f'proc {name} ' + ' '.join('abcdef'[:arity]) + '\nreturn 0\nend\n'
        rows.extend([f'proc {name} {arity} -----/-----', f'flow {name} : ret (n 0x0)'])
    return imports + 'system implements HighProfile\n' + body, '\n'.join(rows) + '\n'


def check(work, body, rows, expected=None):
    (work / 'High.form').write_text(body)

    def run(pin):
        spec = f'architecture 2\nmodule High {pin}\n{rows}'.encode()
        (work / 'HighProfile.form').write_bytes(spec)
        return subprocess.run([ROOT / 'form', '--check', '--architecture',
                               '2:' + sha256(spec).hexdigest() + ' High', 'High.form'],
                              cwd=work, capture_output=True, text=True, timeout=90)

    result = run('0' * 64)
    # Imported theorem failures can precede the system closure check.
    stale = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', result.stderr)
    if stale:
        result = run(stale[1])
    if expected is None:
        if not stale or result.returncode:
            raise AssertionError(result.stderr)
    elif (result.returncode != 1 or result.stderr != f'declaration {expected} failed type checking\n'
          or (expected.startswith('ArchFlow_') and not stale)):
        raise AssertionError((expected, result.stderr))
    else:
        print('rejected', expected)


def exercise(work, files):
    for source in files:
        dest = work / source.name
        if dest.exists():
            raise AssertionError(dest)
        shutil.copyfile(source, dest)
    body, rows = project(work, True)
    check(work, body, rows)
    for old, new in [('memory > 49152', 'memory > 49153'),
                     ('memory > 3072 goto bad', 'memory > 3073 goto bad'),
                     ('memory - 3072', 'memory - 3071'),
                     ('store64 policy rc 32', 'store64 policy rc 24'),
                     ('memory = 3072', 'memory = 3073'),
                     ('if accel == 1 goto bad', 'if accel == 0 goto bad')]:
        check(work, change(body, old, new), rows, 'ArchFlow_runMain_parse')
    check(work, change(body, 'store64 policy 0 32', 'store64 policy 1 32'), rows, 'ArchFlow_runMain')
    body, rows = project(work, False)
    check(work, body, rows)
    for proc, old, new, anchor, replacement in [
        ('Policy', 'load64 policy 32', 'load64 policy 24',
         'read64 policy (lit 0x20) (fun', 'read64 policy (lit 0x18) (fun'),
        ('Policy', 'vmScratch vm p\nif rc != 1', 'vmScratch vm p\nif rc != 0',
         'eq ack one', 'eq ack (lit 0x0)'),
        ('Extra', 'store32 slot 4 Region_slot', 'store32 slot 3 Region_slot',
         'write32 slot z (lit 0x4)', 'write32 slot z (lit 0x3)'),
        ('Extra', 'extra > 46080', 'extra > 46081', '0xb400', '0xb401'),
    ]:
        mutant = change(body, old, new)
        check(work, mutant, rows, 'ArchFlow_vm' + proc)
        plan = work / ('LaunchRamDispatch.form' if proc == 'Policy' else 'LaunchRamFlow.form')
        original = plan.read_text()
        try:
            plan.write_text(change(original, anchor, replacement))
            check(work, mutant, rows, 'lr' + proc + 'Checked')
        finally:
            plan.write_text(original)


if __name__ == '__main__':
    manifest = ROOT / 'scripts/kernel/tenant/launcher.sha256'
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp), (ROOT / row.split()[1] for row in manifest.read_text().splitlines()))
