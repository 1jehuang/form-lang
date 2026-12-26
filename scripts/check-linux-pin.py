#!/usr/bin/env python3
"""Pin the Form ISA image of a backend source with @image.

usage: check-linux-pin.py [--pins-from LINUX.form] [--host FORM] LINUX.form [WORKDIR]

Compiles LINUX.form (declaration-free, as rebuild does) with --unverified,
splits its rows into imported literal chunks, appends the pin theorem
  forall (P : ImageFold -> Prop), P expected -> P @image
to the same source text and compiles that root WITH proof checking. The
build fails unless the pin is accepted and both builds emit identical rows.
With --host, the gate also runs FORM --rebuild, requires the rebuilt host
to equal FORM byte for byte (so it is the shipped host), requires module
17 in the published OUT.isa bundle to equal the pinned rows and checks
all linked module slots against that bundle with Form.
Pins are regenerated on every run, so a stale pin cannot be committed.
--pins-from takes the rows from another source (rejection tests only).
"""
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORM = str(ROOT / 'form')
CHUNK = 300
FOLD = ('forall (W : Type2) (I : Type3), (W -> W) -> (W -> W) -> W -> '
        '(W -> W -> W -> W -> I -> I) -> I -> I')
BINDERS = ('(W : Type2) (I : Type3) (even : W -> W) (odd : W -> W) (z : W) '
           '(row : W -> W -> W -> W -> I -> I)')


def word(n):
    s = 'z'
    for b in bin(n)[2:] if n else '':
        s = ('odd ' if b == '1' else 'even ') + (f'({s})' if s != 'z' else s)
    return s


def compile_(src, out, verified):
    cmd = [FORM] + ([] if verified else ['--unverified']) + ['--kind', 'form', str(src), str(out)]
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=src.parent)
    return r.returncode, (r.stdout + r.stderr).strip()


def bundle_module(path, mid):
    d = Path(path).read_bytes()
    w = struct.unpack(f'<{len(d) // 8}Q', d)
    i = 0
    while i + 1 < len(w) and w[i]:
        if w[i] == mid:
            return struct.pack(f'<{w[i + 1]}Q', *w[i + 2:i + 2 + w[i + 1]])
        i += 2 + w[i + 1]
    return None


def main(argv):
    pins_from = host = None
    while len(argv) > 2 and argv[1] in ('--pins-from', '--host'):
        if argv[1] == '--pins-from':
            pins_from = Path(argv[2]).resolve()
        else:
            host = Path(argv[2]).resolve()
        argv = argv[:1] + argv[3:]
    if len(argv) not in (2, 3):
        sys.exit(__doc__)
    linux = Path(argv[1]).resolve()
    work = Path(argv[2]) if len(argv) == 3 else Path(tempfile.mkdtemp())
    work.mkdir(parents=True, exist_ok=True)
    try:
        rows_src = pins_from or linux
        plain = work / 'plain.form'
        shutil.copyfile(rows_src, plain)
        rc, msg = compile_(plain, work / 'plain.bin', False)
        if rc:
            sys.exit(f'check-linux-pin: {rows_src} does not compile: {msg}')
        data = (work / 'plain.bin').read_bytes()
        if len(data) % 32:
            sys.exit('check-linux-pin: image is not whole four-word rows')
        ws = struct.unpack(f'<{len(data) // 8}Q', data)
        rows = [ws[i:i + 4] for i in range(0, len(ws), 4)]
        chunks = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)]
        (work / 'LPin0.form').write_text(f'def ImageFold : Type4 := {FOLD}\n')
        for k, c in enumerate(chunks, 1):
            body = 'tail'
            for r in reversed(c):
                body = '(row ({}) ({}) ({}) ({}) {})'.format(*map(word, r), body)
            (work / f'LPin{k}.form').write_text(
                f'import LPin{k - 1}\ndef lchunk{k} : {FOLD} :=\n'
                f'  fun {BINDERS} (tail : I) =>\n  {body}\n')
        e = 'nil'
        for k in reversed(range(1, len(chunks) + 1)):
            e = f'(lchunk{k} W I even odd z row {e})'
        root = work / 'root.form'
        root.write_text(f'import LPin{len(chunks)}\n' + linux.read_text() +
                        f'\ndef expected : ImageFold := fun {BINDERS} (nil : I) =>\n  {e}\n'
                        'theorem pinned : forall (P : ImageFold -> Prop), P expected -> P @image\n'
                        '  by term fun (P : ImageFold -> Prop) (h : P expected) => h\n')
        rc, msg = compile_(root, work / 'root.bin', True)
        if rc:
            sys.exit(f'check-linux-pin: pin rejected for {linux.name}: {msg.splitlines()[-1]}')
        if pins_from is None and (work / 'root.bin').read_bytes() != data:
            sys.exit('check-linux-pin: pinned build emits different rows')
        shipped = ''
        if host is not None:
            r = subprocess.run([str(host), '--rebuild', str(work / 'host')], capture_output=True,
                               text=True, cwd=ROOT)
            if r.returncode:
                sys.exit(f'check-linux-pin: rebuild failed: {(r.stdout + r.stderr).strip()}')
            if (work / 'host').read_bytes() != host.read_bytes():
                sys.exit(f'check-linux-pin: {host} is not its own rebuild')
            if bundle_module(work / 'host.isa', 17) != data:
                sys.exit('check-linux-pin: shipped module 17 rows differ from the pinned rows')
            subprocess.run([sys.executable, '-IB', ROOT / 'scripts/check-linux-image.py',
                            work / 'host'], check=True)
            shipped = f', equal to module 17 of the shipped {host.name}'
        print(f'linux pin: {len(rows)} rows in {len(chunks)} chunks pinned to {linux.name}{shipped}')
    finally:
        if len(argv) != 3:
            shutil.rmtree(work)


if __name__ == '__main__':
    main(sys.argv)
