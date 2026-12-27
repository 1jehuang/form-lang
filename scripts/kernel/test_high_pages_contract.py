"""Negative-only guest checks for the single-machine high RAM contract.

Copy the production sources privately. Repin only the changed source
closure, never the independent contract. No assembly or boot is needed.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]

# Module, segment, exact source edit. An optional simultaneous flow edit
# must instead fail the specified independent law, not just byte equality.
CASES = (
    ('Ramdisk', 'pgTakeUser', 'call kZero frame 4096', 'call kZero frame 2048'),
    ('Ramdisk', 'pgGive', 'if page < 0xffff8000c0000000 goto low',
     'if page < 0xffff800400000000 goto low'),
    ('Ramdisk', 'pgRamCheck', 'if limit > 0xf40000000 goto bad', 'if limit > 0xf40100000 goto bad'),
    ('NewcExtent', 'ramMap', 'slots = high + 128', 'slots = high + 120'),
    ('NewcExtent', 'ramMap', 'ok = call kVacant slots dirs', 'ok = call kVacant slots mib'),
    ('NewcExtent', 'ramInit', 'if mib > 46080 goto bad\nlimit = mib << 20',
     'if mib > 46081 goto bad\nlimit = mib << 20'),
    ('NewcExtent', 'ramInit', 'if x != 0 goto done', 'if x != 1 goto done'),
    ('Pages', 'pgRetire_recycle', 'call pgGive pool', 'call pgGive link'),
    ('AddressSpace', 'spPut', 'call pgGive page', 'call pgGive 0'),
    ('AddressSpace', 'spWalk_loop', 'spJudge child 0 0', 'spJudge child 0 1'),
    ('AddressSpace', 'spWalk_backed', 'spJudge copy 0 level', 'spJudge copy 0 1'),
    ('Move', 'moveCall_scan', 'if phys < 0xc0000000 goto canonical',
     'if phys < 0x400000000 goto canonical'),
    ('Ramdisk', 'pgTakeUser', 'call kZero frame 4096', 'call kZero frame 2048',
     ('RamFramesFlow', 'zero frame size', 'zero frame (lit 0x800)', 'RamTakeChecked')),
    ('NewcExtent', 'ramInit', 'if x != 0 goto done', 'if x != 1 goto done',
     ('RamBootFlow', 'eq paired z', 'eq paired one', 'ramGrantChecked')),
    ('AddressSpace', 'pgTakeDepth', 'if level != 1 goto low', 'if level != 2 goto low',
     ('AddressSpaceFlow', 'eq level (lit 0x1) (user ret)', 'eq level (lit 0x2) (user ret)',
      'ForkDepthChecked')),
    ('AddressSpace', 'spJudge', 'if level != 1 goto fail', 'if level != 2 goto fail',
     ('AddressSpaceFlow', 'eq level (lit 0x1) (eq mode z', 'eq level (lit 0x2) (eq mode z',
      'ForkJudgeChecked')),
    ('Move', 'moveCall_scan', 'if t != 1 goto fault\ncanonical:', 'if t != 0 goto fault\ncanonical:',
     ('MoveFlow', 'eq yes (lit 0x1) canonical fault', 'eq yes z canonical fault', 'MoveScanChecked')),
)


def mutate(path, old, new):
    data = path.read_bytes()
    if data.count(old.encode()) != 1 or old == new:
        raise AssertionError((path.name, 'expected one mutation site', old))
    path.write_bytes(data.replace(old.encode(), new.encode()))
    return data


def check(work, source):
    result = subprocess.run([ROOT / 'form', '--check', source.name], cwd=work,
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=240)
    if result.returncode != 1:
        raise AssertionError((source.name, result.returncode, result.stderr))
    return result.stderr


def exercise(work, kernel):
    for source in kernel.glob('*.form'):
        shutil.copyfile(source, work / source.name)
    profile = work / 'Architecture.form'
    original = profile.read_bytes()
    for module, segment, old, new, *paired in CASES:
        source = work / (module + '.form')
        code = mutate(source, old, new)
        expected = 'ArchFlow_' + segment
        if paired:
            name, before, after, expected = paired[0]
            plan = work / (name + '.form')
            flow = mutate(plan, before, after)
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
        if rejected != f'declaration {expected} failed type checking\n'.encode():
            raise AssertionError((segment, expected, rejected))
        source.write_bytes(code)
        if paired:
            plan.write_bytes(flow)
        print(f'{module}: rejected repinned {expected}')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp), ROOT / 'scripts/kernel')
