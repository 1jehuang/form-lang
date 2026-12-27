"""Private source re-pins and independent sealed /opt contracts. No boot or assembly."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
KERNEL = Path(__file__).resolve().parent
STALE = r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n'


def check(work, root):
    return subprocess.run([ROOT / 'form', '--check', root + '.form'], cwd=work,
                          text=True, capture_output=True, timeout=600)


def repin(work, root):
    profile = work / 'Architecture.form'
    original = (KERNEL / profile.name).read_text()
    profile.write_text(original)
    stale = check(work, root)
    match = re.fullmatch(STALE, stale.stderr)
    if stale.returncode != 1 or not match:
        raise AssertionError((root, 'expected stale source', stale.stderr))
    prefix = 'module ' + root + ' '
    update, n = re.subn(r'(?m)^' + prefix + '[0-9a-f]{64}$', prefix + match[1], original)
    if n != 1 or update == original:
        raise AssertionError((root, 'expected one local source pin'))
    profile.write_text(update)
    return check(work, root)


def positive(work, root, *terms):
    source = work / (root + '.form')
    body = source.read_text()
    source.write_text(body + '\n# Local software-root control.\n')
    # Stop at a separate, deliberately stale source after the local checks.
    # Never request a fresh contract or run the whole-profile replay.
    other = work / 'Entry.form'
    entry = other.read_text()
    other.write_text(entry + '\n# Independent profile stop.\n')
    result = repin(work, root)
    other.write_text(entry)
    source.write_text(body)
    for term in terms:
        if f'checked {term} by term' not in result.stdout.splitlines():
            raise AssertionError((root, term, result.stderr))
    # The independent profile pin may reject this temporary source closure.
    if result.returncode and not (result.returncode == 1 and re.fullmatch(STALE, result.stderr)):
        raise AssertionError((root, result.stderr))
    print(root, 'checked', *terms, flush=True)


def edit(text, old, new):
    if text.count(old) != 1 or old == new:
        raise AssertionError(('expected one mutation site', old))
    return text.replace(old, new)


def reject(result, term):
    if result.returncode != 1 or result.stderr != f'declaration {term} failed type checking\n':
        raise AssertionError((term, result.stderr))
    print('rejected', term, flush=True)


def cases(work, module, proc, mutations):
    source = work / (module + '.form')
    body = source.read_text()
    start = body.index('proc ' + proc + ' ')
    end = body.index('\nend\n', start)
    plan = work / 'SoftTools.form'
    flow = plan.read_text()
    guard = flow.index('def SoftGuard ')
    stop = flow.index('def SoftOwner ')
    for old, new, *paired in mutations:
        source.write_text(body[:start] + edit(body[start:end], old, new) + body[end:])
        reject(repin(work, module), 'ArchFlow_' + proc)
        if paired:
            # Change code and the local plan together, never the independent law.
            plan.write_text(flow[:guard] + edit(flow[guard:stop], *paired) + flow[stop:])
            reject(repin(work, module), 'SoftClosedChecked')
            plan.write_text(flow)
    source.write_text(body)


def exercise(work):
    for source in KERNEL.glob('*.form'):
        shutil.copyfile(source, work / source.name)
    positive(work, 'Ramdisk', 'ArchFlow_optInsert', 'ArchFlow_apiGuard', 'ArchFlow_stampOwner',
             'SoftClosedChecked', 'ArchLaw_SoftClosedChecked')
    cases(work, 'Ramdisk', 'optInsert', [
        ('if node == 0 goto done', 'if node == 1 goto done'),
        ('if mode != 0x416d goto done', 'if mode != 0x41ed goto done'),
        ('if ok != 1 goto done', 'if ok != 2 goto done'),
        ('if ok != 4 goto done', 'if ok != 5 goto done'),
        ('ok = load32 root', 'ok = load16 root'),
        ('0x74706f2f', '0x74706f30'),
        ('store64 s root 72', 'store64 s root 64'),
        ('store64 s root 72', 'store64 s path 72'),
    ])
    cases(work, 'Ramdisk', 'apiGuard', [
        ('root = load64 s 72', 'root = load64 s 64'),
        ('if x <= 1 goto ordinary', 'if x <= 2 goto ordinary',
         'lt (lit 0x1) phase', 'lt (lit 0x2) phase'),
        ('call nsInside root path', 'call nsInside path root',
         'inside root path', 'inside path root'),
        ('return 5', 'return 0', 'ret (lit 0x5)', 'ret (lit 0x0)'),
        ('call apiZone path x 0', 'call apiZone path x 1'),
    ])
    cases(work, 'Ramdisk', 'stampOwner', [
        ('if i == 0 goto finish', 'if i == 0 goto owned'),
        ('if i > x goto finish', 'if i >= x goto finish'),
        ('if i == 1 goto owned', 'if i == 2 goto owned'),
        ('call nsInside root p', 'call nsInside p root'),
        ('if nr == 332 goto wide', 'if nr == 333 goto wide'),
        ('store64 dst 0 28', 'store64 dst 0 20'),
        ('store64 dst 0 20', 'store64 dst 0 28'),
        ('call stampRead node dst nr', 'call stampRead 0 dst nr'),
    ])
    cases(work, 'Names', 'nsReserved', [
        ('if hit == 5 goto deny', 'if hit == 5 goto allow'),
    ])
    cases(work, 'Stat', 'stampRead', [
        ('ids = load64 info 48', 'ids = load64 info 40'),
        ('store64 dst ids 28', 'store64 dst ids 20'),
        ('store64 dst ids 20', 'store64 dst ids 28'),
    ])


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp))
