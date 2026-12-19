#!/usr/bin/env python3
"""Compare TsoPool to real HAL bitmap/bump and mm.rs snapshots, then kill mutants.

Checks FormLang/TsoPool*.form with ./form plus mutants. Every Rust snapshot is then
checked in Form against the TsoPool model (FormLang/TsoPoolOracle.form, po_line), in
parallel chunks cached by content hash. The legacy Lean probe (lake) still runs as a
cross-check until it is retired. Optional argument: rust-kernel root.
This tests sequential data correspondence, NOT hardware or compiler refinement.
Each snapshot has one contiguous region, coherent count/hint/optional summary,
empty stack, no pin/CoW/charge. Compare result/address, bump start and remaining
bytes, and every bitmap word. No assertion about projected-out metadata writes.
"""
import argparse
import concurrent.futures
import hashlib
from pathlib import Path
import random
import re
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def form_gate(root, old, new, decl):
    """./form --check FormLang/{root}.form, then a copy-based mutant that must fail at decl."""
    subprocess.run(['./form', '--check', f'FormLang/{root}.form'], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL)
    src = (ROOT / f'FormLang/{root}.form').read_text()
    if src.count(old) != 1:
        raise SystemExit(f'{root} mutant anchor drift: {old}')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', work / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
        shutil.copy2(ROOT / 'form', work / 'form')
        (work / f'FormLang/{root}.form').write_text(src.replace(old, new))
        r = subprocess.run(['./form', '--check', f'FormLang/{root}.form'], cwd=work,
                           capture_output=True, text=True)
        if r.returncode == 0 or f'declaration {decl} failed type checking' not in r.stdout + r.stderr:
            raise SystemExit(f'{root} mutant not rejected at {decl}: {(r.stdout + r.stderr)[-500:]}')
    print(f'{root}.form checked; mutant rejected at {decl}')


HEX = '0123456789abcdef'
OPS = ('zero', 'one', 'two', 'three', 'four', 'five')


def hexN(n):
    """BinNat literal through FormLang/HexLit.form (little-endian hex digits)."""
    digits = []
    while n:
        digits.append(HEX[n & 15])
        n >>= 4
    return '(hdec ' + ''.join(f'(h{d} ' for d in digits) + 'hz' + ')' * len(digits) + ')'


def hexBL(xs):
    return ''.join(f'(blcons {hexN(x)} ' for x in xs) + 'blnil' + ')' * len(xs)


def oracle_line(i, row, out):
    """One snapshot as a PLine theorem: the TsoPool model probe equals the Rust output."""
    op, n, cursor, w, f, *bm = row
    ret, nxt, rem, *cells = out
    heap = [bm[0] if bm else 0, cursor, *bm]  # Lean probe: m 1 = cursor, m a = bm[a-2]
    args = f'{OPS[op]} {hexN(n)} {hexN(w)} {hexN(f)} i{i} {hexN(ret)} {hexN(nxt)} {hexN(rem)} e{i}'
    return (f'def i{i} : BL := {hexBL(heap)}\ndef e{i} : BL := {hexBL(cells)}\n'
            f'theorem v{i} : PLine {args} :=\n  po_line {args} (fun (P : Bit -> Prop) (q : P yes) => q)\n')


def form_imports(name, seen=None):
    seen = set() if seen is None else seen
    if name not in seen:
        seen.add(name)
        for line in (ROOT / f'FormLang/{name}.form').read_text().splitlines():
            if line.startswith('import '):
                form_imports(line.split()[1], seen)
    return seen


def form_oracle(rows, actual, cap=30000):
    """Check every snapshot against the Form model (FormLang/TsoPoolOracle.form, po_line).

    Chunks stay under the checker's source-size cap. A pass is cached by the hash of ./form,
    every transitively imported module and the generated chunks (vectors and Rust output).
    """
    lines = [oracle_line(i, list(map(int, row.split())), list(map(int, out.split())))
             for i, (row, out) in enumerate(zip(rows, actual))]
    chunks, cur = [], []
    for text in lines:
        if cur and sum(map(len, cur)) + len(text) > cap:
            chunks.append(cur)
            cur = []
        cur.append(text)
    chunks.append(cur)
    digest = hashlib.sha256((ROOT / 'form').read_bytes())
    for name in sorted(form_imports('TsoPoolOracle')):
        digest.update(name.encode() + b'\0' + (ROOT / f'FormLang/{name}.form').read_bytes())
    for text in lines:
        digest.update(text.encode())
    stamp = Path(os.getenv('XDG_CACHE_HOME', Path.home() / '.cache')) / 'form-lang/tso-pool-oracle' / digest.hexdigest()
    if stamp.exists():
        print(f'Form oracle: {len(rows)} snapshots cached ({digest.hexdigest()[:12]})')
        return
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', work / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
        shutil.copy2(ROOT / 'form', work / 'form')
        # Control: snapshot 0 with its expected next start 4096 changed to 4097 everywhere.
        bad = chunks[0][0].replace('(hdec (h0 (h0 (h0 (h1 hz)))))', '(hdec (h1 (h0 (h0 (h1 hz)))))')
        if bad == chunks[0][0]:
            raise SystemExit('Form oracle control anchor drift')
        counter = iter(range(1 << 30))

        def check(chunk, control=False):
            """Check one chunk; split it on a checker budget exhaustion (never on a refutation)."""
            name = f'TsoPoolOracleV{next(counter)}'
            (work / f'FormLang/{name}.form').write_text('import TsoPoolOracle\n' + (bad if control else ''.join(chunk)))
            r = subprocess.run(['./form', '--check', f'FormLang/{name}.form'], cwd=work, capture_output=True, text=True)
            log = r.stdout + r.stderr
            if control:
                if r.returncode == 0 or 'failed type checking' not in log:
                    raise SystemExit('Form oracle accepted a corrupted expected value')
                return
            if r.returncode != 0:
                if 'checker budget exhausted' in log and len(chunk) > 1:
                    half = len(chunk) // 2
                    check(chunk[:half])
                    check(chunk[half:])
                    return
                raise SystemExit(f'Form oracle rejected {name}: {log[-500:]}')
        jobs = max(1, (os.cpu_count() or 2) * 3 // 4)
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            futures = [pool.submit(check, chunks[0], True)] + [pool.submit(check, c) for c in chunks]
            for future in concurrent.futures.as_completed(futures):
                future.result()
    stamp.parent.mkdir(parents=True, exist_ok=True)
    stamp.write_text(f'{len(rows)} snapshots\n')
    print(f'Form oracle: {len(rows)} HAL snapshots match the TsoPool model (po_line); control rejected')


def cases():
    rng = random.Random(0xFA1)
    for n in (0, 1, 2, 63, 64, 65, 127, 128, 129, 513, 4097):
        for cursor in sorted({0, n // 2, n}):
            for free in (0, (1 << cursor) - 1, 1 << (cursor - 1) if cursor else 0,
                         rng.getrandbits(cursor)):
                bm = [(free >> i) & ((1 << 64) - 1) for i in range(0, n, 64)]
                first = next((i for i, w in enumerate(bm) if w), len(bm))
                for w in sorted({0, first, len(bm), len(bm) + 1, 1}):
                    yield [2, n, cursor, w, 0, *bm]  # raw take including bad hints
                    if w <= first:
                        for op in (0, 4):  # alloc_frame without and with summary
                            yield [op, n, cursor, w, 0, *bm]
                for f in sorted({0, 1, 63, 64, 127, 128, max(cursor - 1, 0), cursor, n, n + 64}):
                    for op in (1, 3, 5):  # guarded deallocation, raw release, carve count f
                        yield [op, n, cursor, 0, f, *bm]
    # Every shift count, including the sign bit, in a nonzero word.
    for b in range(64):
        yield [0, 128, 128, 0, 0, 0, 1 << b]
        yield [1, 128, 128, 0, 64 + b, 0, 0]


def methods(mm):
    for name in ('enable_summary', 'next_free_word', 'alloc_frame', 'alloc_contiguous',
                 'try_dealloc_frame_inner'):
        matches = re.findall(rf'^    (?:pub )?fn {name}\(.*?^    }}$', mm, re.M | re.S)
        if len(matches) != 1:
            raise ValueError(f'expected one mm.rs method {name}')
        yield matches[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', type=Path, nargs='?', default=ROOT.parent / 'rust-kernel')
    src = parser.parse_args().kernel.resolve() / 'crates/hal/src'
    form_gate('TsoPool', '  Rq s (withI (writeP s c zero zero) (aput Bit (pins s) c no))', '  Rq s (withI (writeP s c zero zero) (pins s))', 'pstep_drop')
    form_gate('TsoPoolBin', '(r (shr a) (shr b))) k', '(r (shr a) (shr a))) k', 'pb_bw_sound')
    form_gate('TsoPoolOracle', '(fun (g : N) (a : Nat) (v : N) => bfa g)', '(fun (g : N) (a : Nat) (v : N) => g)', 'po_ret')
    form_gate('TsoPoolObserved', 'pheld (withH x (grant H one roK64)) one roK64 :=', 'pheld (withH x (grant H one roK64)) zero roK64 :=', 'ro_q1g')
    rows = [' '.join(map(str, row)) for row in cases()]
    vectors = '\n'.join(rows) + '\n'

    def run(cmd):
        return subprocess.check_output(cmd, input=vectors, cwd=ROOT, text=True).splitlines()

    expected = run(['lake', 'env', 'lean', '--run', 'scripts/TsoPoolProbe.lean'])
    if len(expected) != len(rows):
        raise AssertionError('Lean oracle did not process every vector')
    host = (ROOT / 'scripts/tso-pool-probe.rs').read_text()
    host += '\nimpl FrameAllocator {\n' + '\n'.join(methods((src / 'mm.rs').read_text())) + '\n}\n'
    modules = ('frame_bitmap', 'frame_bump', 'frame_stack')
    host += ''.join(f'pub mod {name};\n' for name in modules)
    originals = {name: (src / f'{name}.rs').read_text() for name in modules}
    controls = [
        ('frame_bitmap', 'let n = w & !(1u64 << bit);', 'let n = w;', 'no clear'),
        ('frame_bitmap', 'word >= bm.len() || (bm[word] >> bit) & 1 == 1',
         'word >= bm.len()', 'double free'),
        ('frame_bump', '*start = a + needed;', '*start = a;', 'stationary cursor'),
        ('frame_bitmap', 'let mut i = from;', 'let mut i = from.min(0);', 'ignored hint'),
    ]
    with tempfile.TemporaryDirectory(prefix='tso-pool-') as temp:
        work = Path(temp)
        (work / 'main.rs').write_text(host)
        for mutation in [None, *controls]:
            sources = originals.copy()
            if mutation:
                module, old, new, label = mutation
                if sources[module].count(old) != 1:
                    raise ValueError(f'source drift: {old}')
                sources[module] = sources[module].replace(old, new)
            for name, code in sources.items():
                (work / f'{name}.rs').write_text(code)
            subprocess.run(['rustc', '--edition=2021', '-O', 'main.rs', '-o', 'probe'],
                           check=True, cwd=work)
            actual = run([work / 'probe'])
            if len(actual) != len(rows):
                raise AssertionError('incomplete Rust output')
            differences = [i for i, pair in enumerate(zip(expected, actual)) if pair[0] != pair[1]]
            if not mutation:
                if differences:
                    i = differences[0]
                    raise AssertionError(f'{rows[i]}: Lean={expected[i]}, Rust={actual[i]}')
                print(f'{src}: {len(rows)} HAL/Lean pool snapshots agree')
                form_oracle(rows, actual)
            elif not differences:
                raise AssertionError(f'surviving mutant: {label}')
            else:
                print(f'Control rejected: {label} ({len(differences)} mismatches)')


if __name__ == '__main__':
    main()
