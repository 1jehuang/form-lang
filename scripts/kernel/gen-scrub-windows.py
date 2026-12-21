#!/usr/bin/env python3
"""Bind FormLang/ScrubWin.form to the checkScrub code windows of resident.elf."""
import struct,hashlib
import argparse, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'FormLang/ScrubWin.form'
ap = argparse.ArgumentParser(description='Generate or --check FormLang/ScrubWin.form against resident.elf.')
ap.add_argument('elf', type=Path)
ap.add_argument('--check', action='store_true', help='fail unless the committed windows match ELF')
args = ap.parse_args()
d = args.elf.read_bytes()
phoff=struct.unpack_from('<I',d,28)[0]; n=struct.unpack_from('<H',d,44)[0]
segs=[]
for i in range(n):
    t,off,va,pa,fs,ms,fl,al=struct.unpack_from('<8I',d,phoff+32*i)
    if t==1: segs.append((pa,off,fs))
def rd(a,k):
    for pa,off,fs in segs:
        if pa<=a<pa+fs: return d[off+a-pa:off+a-pa+k]
def lit(x):
    if x==0: return 'nz'
    return f'(n{x&1} {lit(x>>1)})' if True else ''
def L(x):
    s=lit(x); return s
def nat(k):
    return 'zero' if k==0 else f'(succ {nat(k-1)})' if k<4 else {}[0]
W=[(0x1003da,26),(0x100629,32),(0x11e000,191)]
o=['import ScrubDecode','',
'# The three code windows checkScrub caches from resident.elf, and the fetch',
'# that decodes them. The bytes are generated from the ELF by',
'# scripts/kernel/gen-scrub-windows.py; the build compares them to the ELF.',
'# The window bytes are the binding. No whole-ELF hash is recorded, so a rebuild',
'# that changes only bytes outside these windows still matches.']
for i,(a,k) in enumerate(W,1):
    b=rd(a,k)
    body='bsnil'
    for x in reversed(b): body=f'(bscons {L(x)} {body})' if False else f'(bscons {L(x)} {body})'
    o.append(f'def scB{i} : N := {L(a)}')
    o.append(f'def scX{i} : N := {L(a+k)}')
    o.append(f'def scW{i} : Bytes := {body}')
o.append('def scDrop : Nat -> Bytes -> Bytes := fun (k : Nat) => natRec (fun (x : Nat) => Bytes -> Bytes) (fun (l : Bytes) => l)\n  (fun (x : Nat) (r : Bytes -> Bytes) (l : Bytes) => r (bytesRec (fun (z : Bytes) => Bytes) bsnil (fun (b : N) (t u : Bytes) => t) l)) k')
o.append('''def scWin : N -> N -> Bytes -> N -> ScDec -> ScDec := fun (b x : N) (w : Bytes) (pc : N) (d : ScDec) =>
  pick ScDec (andB (xle b pc) (notB (xle x pc))) (scDecode (scDrop (val (lowK u8 (nsub pc b))) w)) d
# Windows are shorter than 256 bytes, so the low byte is the exact in-window offset
# and an out-of-window pc never builds a large unary offset.
# Code is fixed: the fetch ignores the store history.
def scFetchW : ScFetch := fun (st : Bytes) (pc : N) => scWin scB1 scX1 scW1 pc (scWin scB2 scX2 scW2 pc (scWin scB3 scX3 scW3 pc odnone))''')
for a in [0x11e032,0x11e03f,0x11e04c]:
    o.append(f'theorem sw_stos_{a:x} (st : Bytes) : Eq ScDec (scFetchW st {L(a)}) (odsome ostos three) := eq_refl (odsome ostos three)')
for a in [0x11e059,0x11e068,0x11e077]:
    o.append(f'theorem sw_scas_{a:x} (st : Bytes) : Eq ScDec (scFetchW st {L(a)}) (odsome oscas three) := eq_refl (odsome oscas three)')
def bign(k): return f'(ofU {k})' 
text = '\n'.join(o) + '\n'
if args.check:
    if TARGET.read_text() != text:
        sys.exit('FAIL: FormLang/ScrubWin.form does not match the code windows of ' + str(args.elf))
    print('PASS: ScrubWin windows match', args.elf)
else:
    TARGET.write_text(text)
