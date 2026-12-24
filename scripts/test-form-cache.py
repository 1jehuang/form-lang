#!/usr/bin/env python3
"""Regression and rejection tests for the --check verdict cache.

The cache (bootstrap/compile.form) stores a successful plain --check
report under .form-cache/ in the working directory. A hit requires the
stat identity of the running binary and every byte of the resolved import
closure to match the entry. These tests prove each part of the key is
consulted and that every mismatch rechecks instead of trusting the entry.

Hits are detected by planting a marker in the cached report: a hit
prints the marker, a recheck prints the real report.

usage: test-form-cache.py [BINARY]
"""
import os, shutil, subprocess, sys, tempfile, time
from pathlib import Path

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, 'form'))
ROOT_FILE = 'PrimeFetchA.form'


def run(binary, cwd, src, *extra):
    t = time.time()
    r = subprocess.run([binary, '--check', *extra, src], cwd=cwd,
                       capture_output=True, timeout=900)
    return r.returncode, r.stdout, r.stderr, time.time() - t


def entries(cwd):
    d = os.path.join(cwd, '.form-cache')
    return sorted(os.listdir(d)) if os.path.isdir(d) else []


def mark(path):
    """Overwrite the last report byte with 'Z'. Key fields are untouched."""
    data = bytearray(Path(path).read_bytes())
    n = int.from_bytes(data[72:80], 'little')
    assert n > 0
    w = int.from_bytes(data[64:72], 'little')
    off = 80 + 8 * ((w + 7) // 8) + n - 1
    data[off] = ord('Z')
    Path(path).write_bytes(data)


def main():
    tmp = tempfile.mkdtemp(prefix='form-cache-test.')
    try:
        lib = os.path.join(tmp, 'FormLang')
        shutil.copytree(os.path.join(ROOT, 'FormLang'), lib,
                        ignore=shutil.ignore_patterns('*.olean', '.lake'))
        work = os.path.join(tmp, 'work')
        os.mkdir(work)
        binary = os.path.join(tmp, 'form')
        shutil.copy2(BIN, binary)
        src = os.path.join(lib, ROOT_FILE)

        rc, cold, err, t_cold = run(binary, work, src)
        assert rc == 0, err
        names = entries(work)
        assert len(names) == 1, names
        entry = os.path.join(work, '.form-cache', names[0])
        assert os.stat(entry).st_mode & 0o777 == 0o600
        rc, warm, err, t_warm = run(binary, work, src)
        assert rc == 0 and warm == cold, 'cached report differs'
        print(f'cold {t_cold:.2f}s warm {t_warm:.2f}s')

        # The planted marker shows a hit really replays the entry.
        mark(entry)
        rc, out, _, _ = run(binary, work, src)
        assert rc == 0 and out != cold and out.endswith(b'Z'), 'no hit'

        # Stale binary: same bytes, new inode and times, must recheck.
        other = os.path.join(tmp, 'form-copy')
        shutil.copy(binary, other)
        rc, out, _, _ = run(other, work, src)
        assert rc == 0 and out == cold, 'stale binary trusted the entry'

        # Touching the binary in place changes ctime: recheck.
        rc, out, _, _ = run(binary, work, src)
        assert out == cold
        mark(entry)
        os.utime(binary)
        rc, out, _, _ = run(binary, work, src)
        assert rc == 0 and out == cold, 'touched binary trusted the entry'

        # Forged closure bytes in the entry: recheck, then repair the entry.
        rc, out, _, _ = run(binary, work, src)
        assert out == cold
        mark(entry)
        data = bytearray(Path(entry).read_bytes())
        data[80] ^= 1
        Path(entry).write_bytes(data)
        rc, out, _, _ = run(binary, work, src)
        assert rc == 0 and out == cold, 'forged closure accepted'

        # Truncated or garbage entries recheck.
        for junk in (b'', b'\0' * 80, Path(entry).read_bytes()[:-1]):
            Path(entry).write_bytes(junk)
            rc, out, _, _ = run(binary, work, src)
            assert rc == 0 and out == cold, ('junk entry', len(junk))

        # Tampered import: the closure changes, so a false lemma in an
        # imported module is found despite every cached entry.
        rc, out, _, _ = run(binary, work, src)
        imports = [l.split()[1] for l in Path(src).read_text().splitlines() if l.startswith('import ')]
        assert imports, 'root has no imports'
        dep = Path(lib) / (imports[-1] + '.form')
        text = dep.read_text()
        bad = text + '\ntheorem cacheTamper : forall (A : Type), A := fun A => A\n'
        dep.write_text(bad)
        rc, out, err, _ = run(binary, work, src)
        location = f'{dep}:{len(bad.splitlines())}: declaration cacheTamper'
        assert rc == 1 and location.encode() in err, (rc, err)
        dep.write_text(text + '\n')
        rc, out, _, _ = run(binary, work, src)
        assert rc == 0 and out == cold, 'whitespace import edit'
        dep.write_text(text)

        # Failures are never cached, and a cached root is rechecked when
        # its own text changes.
        root_text = Path(src).read_text()
        bad = root_text + '\ntheorem cacheBad : forall (A : Type), A := fun A => A\n'
        Path(src).write_text(bad)
        before = entries(work)
        rc, _, err, _ = run(binary, work, src)
        location = f'{src}:{len(bad.splitlines())}: declaration cacheBad'
        assert rc == 1 and location.encode() in err, (rc, err)
        rc, _, _, _ = run(binary, work, src)
        assert rc != 0 and entries(work) == before, 'failure cached'
        Path(src).write_text(root_text)

        # --unverified never reads the cache.
        names = entries(work)
        for n in names:
            mark(os.path.join(work, '.form-cache', n))
        r = subprocess.run([binary, '--unverified', '--check', src], cwd=work,
                           capture_output=True, timeout=900)
        assert not r.stdout.endswith(b'Z'), '--unverified used the cache'

        # A hit replays reports above the 131072-byte log call limit in
        # chunks (regression: such hits exited 125 with no output).
        big = os.path.join(lib, 'CacheBigReport.form')
        with open(big, 'w') as f:
            f.write('import ' + ROOT_FILE[:-5] + '\n')
            for i in range(830):
                f.write(f'def b{i:04d}' + 'x' * 115 + ' : Prop := Truth\n')
        bwork = os.path.join(tmp, 'big')
        os.mkdir(bwork)
        rc, bcold, err, _ = run(binary, bwork, big)
        assert rc == 0 and len(bcold) > 131072, (rc, len(bcold))
        assert len(entries(bwork)) == 1, 'big report not stored'
        rc, bwarm, err, _ = run(binary, bwork, big)
        assert rc == 0 and bwarm == bcold, ('big hit', rc, len(bwarm))
        print('form cache: all checks passed')
    finally:
        shutil.rmtree(tmp)


if __name__ == '__main__':
    main()
