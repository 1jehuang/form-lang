"""Reject scratch and live-executable implementation drift after source repinning.

Run from the repository root. The production kernel build checks the positive
profile. These negative controls check only until the exact failed flow, never
assembling or booting a second kernel.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
# Module, reflected segment, implementation before and after. Do not change
# any plan, law, or the independent contract footer alongside the code.
CASES = (
    ('Rights', 'scratchMap', 'ok = call kVacant slots 8', 'ok = call kVacant slots 7'),
    ('Rights', 'scratchTake', 'store64 p next 56', 'store64 p cursor 56'),
    ('Pages', 'vmView', 'share = 0\ngoto checkTables\nlowSource:',
     'share = count\ngoto checkTables\nlowSource:'),
    ('Shared', 'shFile', 'if data >= 0xffff800200000000 goto unsupported',
     'if data > 0xffff800200000000 goto unsupported'),
    ('ProcIdentity', 'selfOpen', 'if v != name goto missing', 'if v == name goto missing'),
)


HOST = (('Monitor', 'vmScratch', 'rc = call runSys fd 0 0 0x200000000 285',
         'rc = call runSys fd 0 0 0x1000 285'),)


def check(work, source):
    result = subprocess.run([ROOT / 'form', '--check', source.name], cwd=work,
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=240)
    if result.returncode != 1:
        raise AssertionError((source.name, result.returncode, result.stderr))
    return result.stderr


def exercise(work, files, profile, cases):
    work.mkdir()
    for source in files:
        if (work / source.name).exists():
            raise AssertionError(('ambiguous source', source.name))
        shutil.copyfile(source, work / source.name)
    profile = work / profile
    original = profile.read_bytes()
    for module, segment, old, new in cases:
        source = work / (module + '.form')
        code = source.read_bytes()
        if code.count(old.encode()) != 1:
            raise AssertionError((module, 'expected one mutation site', old))
        source.write_bytes(code.replace(old.encode(), new.encode()))
        profile.write_bytes(original)
        stale = check(work, source)
        digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                              rb'([0-9a-f]{64})\n', stale)
        if not digest:
            raise AssertionError((segment, 'expected stale closure', stale))
        prefix = b'module ' + module.encode() + b' '
        updated, count = re.subn(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$', prefix + digest[1], original)
        if count != 1 or updated == original:
            raise AssertionError((segment, 'expected one changed closure'))
        profile.write_bytes(updated)
        rejected = check(work, source)
        expected = f'declaration ArchFlow_{segment} failed type checking\n'.encode()
        if rejected != expected:
            raise AssertionError((segment, expected, rejected))
        source.write_bytes(code)
        print(f'{module}: rejected repinned ArchFlow_{segment}')


if __name__ == '__main__':
    kernel = ROOT / 'scripts/kernel'
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        manifest = (kernel / 'tenant/launcher.sha256').read_text().splitlines()
        files = (ROOT / row.split()[1] for row in manifest)
        exercise(Path(tmp) / 'host', files, 'BanksProfile.form', HOST)
        exercise(Path(tmp) / 'guest', kernel.glob('*.form'), 'Architecture.form', CASES)
