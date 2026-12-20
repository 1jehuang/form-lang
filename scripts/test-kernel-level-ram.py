"""Run adversarial symbolic-level frames in the unchanged RV64 term checker."""
import importlib
import os
import re
import shutil
from pathlib import Path
import struct
import subprocess
import tempfile

from rv64_guest import halted
import form_eval_bll

native = importlib.import_module('native-build')
address = importlib.import_module('test-kernel-level').address
POISON = 2**64 - 1
STACK, POOL, END = 16760000, 16760144, 16777216


def buckets():
    """Native-inductive constant buckets right after the 5-word level cache.

    Read from bootstrap/term.form (comment range and its boot zeroing), so a
    layout change fails here instead of silently widening the exemption."""
    text = (native.ROOT / 'bootstrap/term.form').read_text()
    m = re.search(r'Constant\s*#?\s*buckets (\d+)\.\.(\d+)', text)
    if not m:
        raise AssertionError('term.form: constant bucket range not found')
    lo, hi = int(m[1]), int(m[2])
    if lo != 9916 or not all(re.search(rf'^\[{a}\] = 0$', text, re.M) for a in range(lo, hi + 1)):
        raise AssertionError(f'term.form: buckets {lo}..{hi} no longer follow the level cache or are not boot-zeroed')
    return hi - lo + 1

# Name -> (committed rows, acceptance bit, interned tables). Require the
# actual boundaries, not merely agreement between two shortened fixtures.
CASES = {
    'continued': (2, 1, 3),
    'interrupted': (1, 0, 2),
    'forged-pointer': (1, 0, 2),
    'full-hit': (72, 1, 213),
    'full-new': (71, 0, 213),
    'full-variable': (71, 0, 213),
    'last-word': (2, 1, 13),
    'last-word-swap': (2, 0, 13),
}


# Expected rows, captured once from the frozen Lean KernelLevelRamReplay and
# committed. The Form evaluator (FormLang/RamBinReplay.form, rpAll) must
# reproduce them byte for byte; no lake is run.
FIXTURE = native.ROOT / 'scripts/fixtures/kernel-level-ram.txt'
MUTANT = ('FormLang/RamBinOps.form',
          'def rbLiftW (c : Bit) (v : N) : N := pick N c (nad v tbOne)',
          'def rbLiftW (c : Bit) (v : N) : N := pick N c (nad v nz)', 'rb_liftw')


def form_rows(root=native.ROOT):
    r = subprocess.run(['./form', '--eval', 'FormLang/RamBinReplay.form', 'rpAllR'],
                       cwd=root, capture_output=True, text=True)
    if r.returncode:
        raise AssertionError(f'form --eval rpAllR failed: {(r.stdout + r.stderr)[-300:]}')
    # rpAllR run-length encodes each row as (value, count) pairs.
    rows = [[v for k in range(0, len(p), 2) for v in [p[k]] * p[k + 1]]
            for p in form_eval_bll.bll(r.stdout)]
    if len(rows) != 4 * len(CASES):
        raise AssertionError(f'form --eval rpAll: {len(rows)} rows')
    out = ''
    for i, name in enumerate(CASES):
        out += name + '\n' + ''.join(' '.join(map(str, row)) + '\n' for row in rows[4*i:4*i+4])
    return out


def mutant():
    path, old, new, decl = MUTANT
    src = (native.ROOT / path).read_text()
    if src.count(old) != 1:
        raise AssertionError(f'mutant anchor drift: {old}')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copytree(native.ROOT / 'FormLang', work / 'FormLang',
                        ignore=shutil.ignore_patterns('*.lean', '*.olean', '.lake', 'Zz*'))
        shutil.copy2(native.ROOT / 'form', work / 'form')
        (work / path).write_text(src.replace(old, new))
        r = subprocess.run(['./form', '--check', 'FormLang/RamBinReplay.form'], cwd=work,
                           capture_output=True, text=True)
        out = r.stdout + r.stderr
        if r.returncode == 0 or f'declaration {decl} failed' not in out:
            raise AssertionError(f'RAM DATA mutant not rejected at {decl}: {out[-300:]}')


def fixtures():
    text = form_rows()
    if text != FIXTURE.read_text():
        got = Path(os.getenv('JCODE_SCRATCH_DIR') or tempfile.gettempdir()) / 'kernel-level-ram.got'
        got.write_text(text)
        raise AssertionError(f'form --eval rpAll differs from the committed RAM fixtures (got: {got})')
    lines = text.splitlines()
    if len(lines) != 5 * len(CASES):
        raise AssertionError('unexpected RAM fixture count')
    for i, (name, (rows, accept, tables)) in enumerate(CASES.items()):
        label, *data = lines[5*i:5*i+5]
        wire, fields, cache, tail = (tuple(map(int, line.split())) for line in data)
        if (label != name or not wire or len(wire) % 2 or len(fields) != 2 * rows or
                len(cache) != 5 or cache[-1] != POOL + 80 * tables or
                len(tail) != cache[-1] - STACK):
            raise AssertionError(f'{name}: malformed RAM fixture')
        yield name, (rows + 1 - accept, accept), wire, fields, cache, tail


def replay(guest, tmp, name, status, wire, fields, cache, tail):
    tmp.mkdir()
    frame = struct.pack(f'<5Q{len(wire)}Q', native.MAX_TEXT, 0, POISON, POISON,
                        len(wire)//2, *wire)
    spans = [(address(native.TXT-4), frame), (address(9911), b'\xff' * (8 * (5 + buckets() + 1))),
             (address(10000), b'\xff' * (8 * (len(fields) + 2))),
             (address(STACK), b'\xff' * (8 * (END - STACK)))]
    loaders = []
    for i, (base, data) in enumerate(spans):
        path = tmp / f'span{i}'
        path.write_bytes(data)
        loaders += ['-device', f'loader,file={path},addr={base},force-raw=on']
    with halted(guest, tmp, loaders, expected_spans=spans) as dump:
        def words(start, count):
            data = dump(address(start), 8 * count, f'words{start}')
            return struct.unpack(f'<{count}Q', data)

        def check(start, expected):
            actual = words(start, len(expected))
            for offset, (got, want) in enumerate(zip(actual, expected)):
                if got != want:
                    raise AssertionError(f'{name}: word {start+offset}: {got} != {want}')

        check(native.TXT-2, status)
        # Only the native-inductive constant buckets (term.form, since 4b2d4ac4)
        # are exempt: zeroed at boot. The word after them must stay poison.
        check(9911, cache + (0,) * buckets() + (POISON,))
        # Stack, temporary, entire pool and *all* untouched tail words,
        # including the final 32 words that never constitute another slot.
        check(STACK, tail + (POISON,) * (END - STACK - len(tail)))
        check(10000 + len(fields), (POISON, POISON))
        slots = words(10000, len(fields))
        for ptr, level in zip(slots, fields):
            if not 2600000 <= ptr < 16600000 or (ptr - 2600000) % 6:
                raise AssertionError(f'{name}: bad global Sort pointer {ptr}')
            check(ptr, (0, level, 0))
        if name == 'full-hit' and slots[-4:-2] != slots[-2:]:
            raise AssertionError('full-pool hit changed the canonical pair')
        if name.startswith('last-word'):
            for x, y in zip(fields[:2], fields[2:]):
                diff = [q for q, (a, b) in enumerate(zip(words(x, 80), words(y, 80))) if a != b]
                if diff != [79]:
                    raise AssertionError(f'{name}: differing offsets {diff}, expected [79]')


def test(tmp):
    mutant()
    guest = native.kernel('term', native.ROOT / 'bootstrap/native.elf', tmp)
    for i, case in enumerate(fixtures()):
        replay(guest, tmp / str(i), *case)
    print(f'PASS (OBSERVED: Form eval fixtures, no lake): {len(CASES)} RV64 level RAM frames, full pool hit/misses, final-word '
          f'contrast, malformed extensions and {END - STACK} checked tail words per halt')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        test(Path(work).resolve())
