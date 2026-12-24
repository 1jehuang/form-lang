#!/usr/bin/env python3
"""Check the mapped subset of the frozen service audit with native Form.

Name matches alone do not certify statement correspondence. For the previously
reviewed subset also require the reviewed mapping, ordered declaration reports
and kernel actions through the last reviewed theorem. Only a new review can
change these pins. This is not a replacement for the still-unmapped roots.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
GEN = runpy.run_path(str(ROOT / 'scripts/gen-form-audit-manifest.py'))
MANIFEST = 'scripts/form-audit-manifest.tsv'
PINS = 'scripts/form-audit-prefixes.tsv'
REPORT = re.compile(r'checked (\S+) by term(?: axioms: (Quot\.sound propext|Quot\.sound|propext))?')


def manifest(base):
    expected = GEN['render'](base)
    if (base / MANIFEST).read_bytes() != expected.encode():
        raise SystemExit('stale audit manifest: regenerate and review the diff')
    return [line.split('\t') for line in expected.splitlines() if line and not line.startswith('#')]


def reviewed_pins(base):
    pins = {}
    for line in (base / PINS).read_text().splitlines():
        if line and not line.startswith('#'):
            f, digest = line.split('\t')
            if f in pins or not re.fullmatch('[0-9a-f]{64}', digest):
                raise SystemExit(f'bad or duplicate reviewed prefix for {f}')
            pins[f] = digest
    return pins


def axiom_allow(base):
    allow = set()
    p = base / 'scripts/form-axiom-allow.tsv'
    if p.exists():
        for line in p.read_text().splitlines():
            if line and not line.startswith('#'):
                f, thm, axs = line.split('\t')
                allow |= {(f, thm, a) for a in axs.split(',')}
    return allow


def closure(base, f, seen):
    if f in seen:
        return
    seen.add(f)
    for m in re.finditer(r'^import (\S+)', (base / f).read_text(), re.M):
        closure(base, f'FormLang/{m.group(1)}.form', seen)


def frame_entries(data, lines, f):
    # Each Form global commits with tag 7 (definition) or 8 (theorem).
    # Zip by position, never by substring or by the presence of a name.
    if len(data) < 8 or len(data) != 8 + 16 * int.from_bytes(data[:8], 'little'):
        raise SystemExit(f'invalid proof frame length in {f}')
    commits = [(8 + 16 * n, op) for n, (op, _) in
               enumerate(struct.iter_unpack('<QQ', memoryview(data)[8:]), 1) if op in (7, 8)]
    if not commits or commits[-1][0] != len(data) or len(commits) != len(lines):
        raise SystemExit(f'incomplete declaration report in {f}')
    entries = {}
    for number, (line, (end, op)) in enumerate(zip(lines, commits), 1):
        match = REPORT.fullmatch(line)
        if not match or match[1] in entries:
            raise SystemExit(f'bad declaration report in {f}: {line}')
        entries[match[1]] = (number, end, op, (match[2] or '').split())
    return entries


def check_frame(f, rows, allow, data, lines):
    entries = frame_entries(data, lines, f)
    reviewed = []
    last = 0
    for root, _, name, status in rows:
        if name not in entries or entries[name][2] != 8:
            raise SystemExit(f'theorem {name} not reported checked in {f}')
        number, end, _, axioms = entries[name]
        for axiom in axioms:
            if (f, name, axiom) not in allow:
                raise SystemExit(f'axiom not allowed in {f}: {name} uses {axiom}')
        if status == 'stmt-reviewed':
            reviewed.append(f'{root}\t{f}\t{name}')
            if number > last:
                last, boundary = number, end
    if not reviewed:
        return None
    # No total length in the prefix. Appending unrelated declarations must
    # not revoke review. Bind names too: the action stream uses indices.
    metadata = '\n'.join(reviewed + lines[:last]).encode()
    return sha256(metadata + b'\0' + data[8:boundary]).hexdigest()


def check_file(base, binary, f, rows, allow):
    # Unlike plain --check, frame export always invokes the checker. The
    # frame and the axiom masks must come from the very same invocation.
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        output = Path(tmp) / 'proof.frame'
        src = base / f
        r = subprocess.run([binary, '--proof-frame', src, output], cwd=tmp, env={'PATH': ''},
                           capture_output=True, text=True, timeout=240)
        if r.returncode or r.stderr:
            m = re.search(r'declaration (\S+) failed', r.stdout + r.stderr)
            raise SystemExit(f'check failed in {f} at {m.group(1) if m else r.stderr[-300:]}')
        data = output.read_bytes()
        lines = r.stdout.splitlines()
        if not lines or lines.pop() != f'{src} -> {output} ({len(data)} term action frame bytes)':
            raise SystemExit(f'missing frame report in {f}')
        return check_frame(f, rows, allow, data, lines)


def run(base):
    binary = Path(os.environ.get('FORM', ROOT / 'form')).resolve(strict=True)
    if (ROOT / 'bootstrap/form.sha256').read_text() != f'{sha256(binary.read_bytes()).hexdigest()}  form\n':
        raise SystemExit('audit requires the pinned Form host')
    rows = manifest(base)
    pins = reviewed_pins(base)
    files = {}
    for row in rows:
        files.setdefault(row[1], []).append(row)
    if set(pins) != {f for _, f, _, status in rows if status == 'stmt-reviewed'}:
        raise SystemExit('reviewed audit files and prefix pins disagree')
    seen = set()
    for f in files:
        closure(base, f, seen)
    for f in sorted(seen):
        if re.search(r'%axiom\b|\bsorry\b', (base / f).read_text()):
            raise SystemExit(f'axiom or sorry in closure: {f}')
    allow = axiom_allow(base)
    for f, group in files.items():
        digest = check_file(base, binary, f, group, allow)
        if pins.get(f) != digest:
            raise SystemExit(f'reviewed prefix changed in {f}: re-review required ({digest})')
    return len(rows), len(GEN['roots'](base)), sum(row[3] == 'stmt-reviewed' for row in rows)


def mutant(edit):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        w = Path(tmp)
        (w / 'FormLang').mkdir()
        for file in (ROOT / 'FormLang').glob('*.form'):
            shutil.copyfile(file, w / 'FormLang' / file.name)
        for f in (MANIFEST, PINS, 'scripts/form-axiom-allow.tsv', 'scripts/form-audit-aliases.tsv',
                  'scripts/proof-witness/Audit.lean'):
            (w / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / f, w / f)
        edit(w)
        try:
            run(w)
        except SystemExit as e:
            return str(e)
        return None


def main():
    n, total, rev = run(ROOT)
    print(f'Form audit: {n}/{total} frozen roots mapped and checked ({100*n/total:.1f}%), '
          f'{rev} stmt-reviewed with pinned prefixes, no unlisted kernel axioms')
    if '--self-test' in sys.argv:
        F = 'FormLang/KServicePump.form'

        # Framing controls only. No synthetic input is accepted as evidence.
        frame = struct.pack('<5Q', 2, 7, 0, 8, 0)
        x, y = 'checked x by term', 'checked y by term'
        for data, lines in ((frame[:-1], [x, y]), (frame, [x]), (frame, [x, x]),
                            (frame, [x, y + ' axioms:']), (frame, [x, y + ' axioms: unknown'])):
            try:
                frame_entries(data, lines, F)
            except SystemExit:
                continue
            raise SystemExit('malformed declaration report accepted')

        def omit(w):
            p = w / MANIFEST
            p.write_text(''.join(line for line in p.read_text().splitlines(True)
                                 if not line.startswith('KServicePump.poll_fits\t')))
        msg = mutant(omit)
        if not msg or not msg.startswith('stale audit manifest'):
            raise SystemExit(f'dropped mapping not rejected: {msg}')

        def delete(w):
            p = w / F
            p.write_text(p.read_text().replace('theorem poll_fits ', 'theorem kp_gone_poll_fits ', 1))
        msg = mutant(delete)
        if not msg or not msg.startswith('missing or ambiguous alias target for KServicePump.poll_fits:'):
            raise SystemExit(f'delete mutant not rejected as missing: {msg}')
        old = 'PFits s -> PFits (Drv_st (drive s fs)) :=\n  kpFLInd'
        def alter(w):
            p = w / F
            t = p.read_text()
            assert old in t
            p.write_text(t.replace(old, 'PFits s -> PFits s :=\n  kpFLInd', 1))
        msg = mutant(alter)
        if not msg or msg != f'check failed in {F} at drive_fits':
            raise SystemExit(f'statement mutant not rejected at drive_fits: {msg}')

        # The same name still has a valid axiom-free proof, but of Truth.
        # Name-only checking used to incorrectly retain review for this case.
        def weaken(w):
            p = w / F
            src = p.read_text().replace('theorem drive_fits ', 'theorem kp_old_drive_fits ', 1)
            p.write_text(src + '\ntheorem drive_fits : Truth := truth\n')
        msg = mutant(weaken)
        if not msg or not msg.startswith(f'reviewed prefix changed in {F}:'):
            raise SystemExit(f'valid weaker claim retained review: {msg}')

        # A mapped theorem that starts to depend on propext must fail.
        def use_axiom(w):
            p = w / F
            t = p.read_text().replace('theorem drive_fits ', 'theorem kp_was_drive_fits ', 1)
            p.write_text(t + '\ndef kpPropext : forall (a b : Prop), (a -> b) -> (b -> a) -> forall (P : Prop -> Prop), P a -> P b := %propext\n'
                         'theorem drive_fits : forall (a : Prop), a -> a by term fun (a : Prop) (h : a) => '
                         'kpPropext a a (fun (x : a) => x) (fun (x : a) => x) (fun (q : Prop) => q) h\n')
        msg = mutant(use_axiom)
        if msg != f'axiom not allowed in {F}: drive_fits uses propext':
            raise SystemExit(f'axiom mutant not rejected: {msg}')
        # Declaring the quotient constants alone is clean, but a mapped
        # theorem that uses Quot.sound must fail.
        Q = ('\ndef kpQ : forall (A : Type3), (A -> A -> Prop) -> Type3 := %quot\n'
             'def kpMk : forall (A : Type3) (r : A -> A -> Prop), A -> kpQ A r := %qmk\n'
             'def kpSound : forall (A : Type3) (r : A -> A -> Prop) (a b : A), r a b -> forall (P : kpQ A r -> Prop), P (kpMk A r a) -> P (kpMk A r b) := %qsound\n')
        def quot_clean(w):
            p = w / F
            p.write_text(p.read_text() + Q)
        msg = mutant(quot_clean)
        if msg:
            raise SystemExit(f'clean quotient declarations refused: {msg}')
        def use_sound(w):
            p = w / F
            t = p.read_text().replace('theorem drive_fits ', 'theorem kp_was_drive_fits ', 1)
            p.write_text(t + Q + 'theorem drive_fits : forall (a : Prop), a -> a by term fun (a : Prop) (h : a) => '
                         'kpSound Type2 (fun (x y : Type2) => a) Type1 Type1 h (fun (q : kpQ Type2 (fun (x y : Type2) => a)) => a) h\n')
        msg = mutant(use_sound)
        if msg != f'axiom not allowed in {F}: drive_fits uses Quot.sound':
            raise SystemExit(f'Quot.sound mutant not rejected: {msg}')
        print('Form audit self-test: malformed reports, missing mapping and theorem, false and weaker '
              'claims, propext and Quot.sound refused, clean quotient accepted')

if __name__ == '__main__':
    main()
