"""PC scratch: check local plans before testing repinned code and paired edits."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
ADMIT = ('setupTransport', 'PcScratchAdmitChecked')
ROUTE = ('scratchTotal', 'PcScratchRouteChecked')
LIMIT = ('fileLimit', 'ScratchFileChecked')
CASES = (
    (ADMIT, 'v = load64 p 4\n', 'v = load32 p 4\n',
     'check read64 record 0x4', 'check read32 record 0x4'),
    (ADMIT, 'if v != 0x300000000 goto no', 'if v != 0x200000000 goto no',
     'record 0xc 0x300000000', 'record 0xc 0x200000000'),
    (ADMIT, 'if v != 192 goto no', 'if v != 96 goto no',
     'header 0x2c 0xc0', 'header 0x2c 0x60'),
    (ADMIT, 'v = load32 p 20\nif v != 1 goto no\np = addr burstEnabled',
     'p = addr burstEnabled', 'check read32 record 0x14 0x1 store', 'store'),
    (ADMIT, 'if mbi != 0x9500 goto regular', 'if mbi != 0x9501 goto regular',
     'eq mbi (lit 0x9500)', 'eq mbi (lit 0x9501)'),
    (ADMIT, 'store8 p 1 1', 'store8 p 1 0',
     'write8 burst (lit 0x1)', 'write8 burst (lit 0x0)'),
    (ROUTE, 'if v != 1 goto invalid', 'if v != 2 goto invalid',
     'eq tag (lit 0x1)', 'eq tag (lit 0x2)'),
    (ROUTE, 'v = load64 p 48\nif v != 0 goto invalid',
     'v = load64 p 48\nif v != 1 goto invalid', 'eq mode z grant', 'eq mode (lit 0x1) grant'),
    (ROUTE, 'v = load8 p\nif v != 0 goto invalid', 'v = load8 p\nif v != 1 goto invalid',
     'eq enabled z', 'eq enabled (lit 0x1)'),
    (LIMIT, 'return 0x40000000\n', 'return 0x80000000\n',
     'ret (lit 0x40000000)', 'ret (lit 0x80000000)'),
    (LIMIT, 'return 0x4000000\n', 'return 0x40000000\n',
     'ret (lit 0x4000000)', 'ret (lit 0x40000000)'),
)


def check(work, root):
    return subprocess.run([ROOT / 'form', '--check', root + '.form'], cwd=work,
                          capture_output=True, text=True, timeout=240)


def changed(text, old, new):
    if text.count(old) != 1 or old == new:
        raise AssertionError(('expected one mutation site', old))
    return text.replace(old, new)


STALE = r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n'


def repin(work, profile, original):
    profile.write_text(original)
    stale = check(work, 'Ramdisk')
    digest = re.fullmatch(STALE, stale.stderr)
    if stale.returncode != 1 or not digest:
        raise AssertionError(('expected stale Ramdisk', stale.stderr))
    updated, count = re.subn(r'(?m)^module Ramdisk [0-9a-f]{64}$',
                             'module Ramdisk ' + digest[1], original)
    if count != 1 or updated == original:
        raise AssertionError('expected one changed closure')
    profile.write_text(updated)
    return check(work, 'Ramdisk')


def exercise(work, kernel):
    for source in kernel.glob('*.form'):
        shutil.copyfile(source, work / source.name)
    profile = work / 'Architecture.form'
    code = work / 'Ramdisk.form'
    plan = work / 'PcScratchFlow.form'
    original, body, flow = profile.read_text(), code.read_text(), plan.read_text()
    laws = check(work, 'PcScratchLaw')
    if laws.returncode:
        raise AssertionError(laws.stderr)
    # Force a local repin without changing any instruction or independent gate.
    code.write_text(body + '\n# local PC scratch control\n')
    clean = repin(work, profile, original)
    for proc, law in (ADMIT, ROUTE, LIMIT):
        for result, name in ((laws, law), (clean, 'ArchLaw_' + law), (clean, 'ArchFlow_' + proc)):
            if f'checked {name} by term' not in result.stdout.splitlines():
                raise AssertionError((name, result.stderr))
    # A later contract closure is independent of these local controls.
    if clean.returncode and not (clean.returncode == 1 and re.fullmatch(STALE, clean.stderr)):
        raise AssertionError(clean.stderr)
    for (proc, law), old, new, before, after in CASES:
        code.write_text(changed(body, old, new))
        for paired in (False, True):
            plan.write_text(changed(flow, before, after) if paired else flow)
            result = repin(work, profile, original)
            name = law if paired else 'ArchFlow_' + proc
            if result.returncode != 1 or result.stderr != f'declaration {name} failed type checking\n':
                raise AssertionError((old, name, result.stderr))
            print(f'Ramdisk: rejected repinned {name}: {old.splitlines()[0]}')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp), ROOT / 'scripts/kernel')
