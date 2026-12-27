"""Private source re-pins and independent stamp contracts. No boot or assembly."""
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
    source.write_text(body + '\n# Local stamp control.\n')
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


def source_cases(work, module, proc, cases):
    code = work / (module + '.form')
    body = code.read_text()
    # A zero-argument procedure ends immediately after its name.
    start = re.search(r'(?m)^proc ' + re.escape(proc) + r'(?= |$)', body).start()
    end = body.index('\nend\n', start)
    for old, new, segment in cases:
        code.write_text(body[:start] + edit(body[start:end], old, new) + body[end:])
        result = repin(work, module)
        reject(result, 'ArchFlow_' + segment)
    code.write_text(body)


def law_cases(work, module, plan, definition, law, cases):
    # Keep the independent statement intact even when it shares a file with the plan.
    path = work / (plan + '.form')
    text = path.read_text()
    start = text.index('def ' + definition + ' ')
    end = text.index('\n\n', start)
    for old, new in cases:
        path.write_text(text[:start] + edit(text[start:end], old, new) + text[end:])
        reject(repin(work, module), law)
    path.write_text(text)


def exercise(work):
    for source in KERNEL.glob('*.form'):
        shutil.copyfile(source, work / source.name)
    positive(work, 'NewcName', 'NsStampChecked', 'ArchLaw_NsStampChecked')
    law_cases(work, 'NewcName', 'NamespaceFlow', 'PNA', 'NsStampChecked', [
        ('allocate (lit 0x1800)', 'allocate (lit 0x1000)'),
        ('shr offset one', 'shr offset z'),
        ('(lit 0x30) stamp', '(lit 0x38) stamp'),
        ('origin serial saved', 'origin count saved'),
        ('origin serial saved', 'origin serial path'),
    ])
    positive(work, 'Notify', 'ArchFlow_watchEvent', 'ArchFlow_stampAdvance',
             'ArchFlow_stampAdvance_commit', 'StampCommitChecked', 'ArchLaw_StampCommitChecked')
    law_cases(work, 'Notify', 'StampAdvance', 'JSAStamp', 'StampCommitChecked', [
        ('plus prev (lit 0x1)', 'plus prev (lit 0x0)'),
        ('write64 p (lit 0x18) f', 'write64 p (lit 0x10) f'),
    ])
    source_cases(work, 'Notify', 'watchEvent', [
        ('call stampAdvance node mask', 'call stampAdvance node 0', 'watchEvent'),
    ])
    source_cases(work, 'Notify', 'stampAdvance', [
        ('if mask != 256 goto done', 'if mask != 257 goto done', 'stampAdvance'),
        ('p = load64 node 48', 'p = load64 node 56', 'stampAdvance'),
        ('now = prev + 1', 'now = prev + 0', 'stampAdvance_commit'),
        ('store64 p prev 24', 'store64 p prev 16', 'stampAdvance_commit'),
    ])
    source_cases(work, 'Names', 'nsAdd', [
        ('v = call kAlloc 6144', 'v = call kAlloc 4096', 'nsAdd'),
        ('offset = offset >> 1', 'offset = offset >> 2', 'nsAdd'),
        ('store64 v entry 48', 'store64 v entry 56', 'nsAdd'),
        ('call nsOrigin n saved', 'call nsOrigin n path', 'nsAdd'),
    ])
    positive(work, 'Names', 'ArchFlow_nsAdd')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp))
