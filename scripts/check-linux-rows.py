#!/usr/bin/env python3
"""Link the Form Linux row constants to bootstrap/linux.form.

FormLang/EmitLinux*.form name each x86 template word enN, where N is the
decimal literal written in bootstrap/linux.form, and spell it as eight
little-endian bytes ebXX. This gate rejects a build when
  * an ebXX byte constant does not denote the byte 0xXX,
  * an enN template does not denote N (eOct: bytes 0..7, eUpper: 4..7),
  * an enN literal does not occur in bootstrap/linux.form, or
  * a template-sized literal in bootstrap/linux.form (>= 2**32) has no
    enN row, unless it is listed in UNMODELLED with a reason.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIGIT = {'zeroN': 0, **{f'w{i}': i for i in range(1, 10)}, **{f'rv{i}': i for i in range(10, 16)}}
# OPEN ratchet: template-sized literals in linux.form with no Form row yet.
# Linking one adds an enN row and removes it here. New ones are rejected.
UNMODELLED_FILE = ROOT / 'scripts/linux-rows-unmodelled.txt'


def dig(t):
    m = re.fullmatch(r'\(succN (\w+)\)', t)
    if m:
        d = DIGIT.get(m.group(1))
        return None if d is None or d >= 15 else d + 1
    return DIGIT.get(t)


def fail(msg):
    print(f'check-linux-rows: {msg}', file=sys.stderr)
    sys.exit(1)


def main(argv):
    linux = Path(argv[1]) if len(argv) > 1 else ROOT / 'bootstrap/linux.form'
    form = '\n'.join(p.read_text() for p in sorted((ROOT / 'FormLang').glob('EmitLinux*.form')))
    byte = {}
    digit = r'(\w+|\(succN \w+\))'
    for name, hi, lo in re.findall(rf'^def eb([0-9a-f]{{2}}) : Count := addN \(timesI {digit} l16\) {digit}$', form, re.M):
        h, l = dig(hi), dig(lo)
        if h is None or l is None:
            fail(f'eb{name}: unknown digit {hi} {lo}')
        if h * 16 + l != int(name, 16):
            fail(f'eb{name} denotes {h * 16 + l:#x}')
        byte[f'eb{name}'] = int(name, 16)
    if len(byte) != len(re.findall(r'^def eb[0-9a-f]{2} ', form, re.M)):
        fail('unparsed ebXX byte constant')
    rows = {}
    for n, kind, args in re.findall(r'^def en(\d+) : .*?:= fun \(R : Count -> Count\) =>\s*\n\s*(eOct|eUpper) R ([^\n]+)$', form, re.M):
        bs = args.split()
        want = 8 if kind == 'eOct' else 4
        if len(bs) != want or any(b not in byte for b in bs):
            fail(f'en{n}: malformed {kind} {args}')
        vals = [byte[b] for b in bs]
        if kind == 'eUpper':
            vals = [0, 0, 0, 0] + vals
        v = int.from_bytes(bytes(vals), 'little')
        if v != int(n):
            fail(f'en{n} denotes {v}')
        rows[int(n)] = kind
    declared = len(re.findall(r'^def en\d+ ', form, re.M))
    if declared != len(rows) or not rows:
        fail(f'parsed {len(rows)} of {declared} enN rows')
    src = linux.read_text()
    lits = {int(x) for x in re.findall(r'(?<![\w.])(\d+)(?![\w.])', src)}
    for n in sorted(rows):
        if n not in lits:
            fail(f'en{n} does not occur in {linux}')
    open_ = {int(x) for x in re.findall(r'^\d+$', UNMODELLED_FILE.read_text(), re.M)}
    big = {x for x in lits if x >= 1 << 32}
    stray = sorted(big - set(rows) - open_)
    if stray:
        fail(f'{len(stray)} template-sized literals in {linux} have no enN row: {stray[:8]}')
    stale = sorted(open_ - (big - set(rows)))
    if stale:
        fail(f'stale entries in {UNMODELLED_FILE.name}: {stale[:8]}')
    print(f'linux rows: {len(byte)} bytes, {len(rows)} templates linked to {linux.name}; '
          f'{len(open_)} literals OPEN (unmodelled)')


if __name__ == '__main__':
    main(sys.argv)
