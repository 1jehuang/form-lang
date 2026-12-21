#!/usr/bin/env python3
"""Bind FormLang/PrimeText.form to the checkPrime code words of resident.elf."""
import struct, argparse, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'FormLang/PrimeText.form'
ap = argparse.ArgumentParser(description='Generate or --check FormLang/PrimeText.form and PrimeFetch{A..E}.form against resident.elf.')
ap.add_argument('elf', type=Path)
ap.add_argument('--check', action='store_true', help='fail unless the committed words match the ELF')
args = ap.parse_args()
d = args.elf.read_bytes()
phoff = struct.unpack_from('<I', d, 28)[0]; n = struct.unpack_from('<H', d, 44)[0]
segs = []
for i in range(n):
    t, off, va, pa, fs, ms, fl, al = struct.unpack_from('<8I', d, phoff + 32 * i)
    if t == 1: segs.append((pa, off, fs))
def byte(a):
    for pa, off, fs in segs:
        if pa <= a < pa + fs: return d[off + a - pa]
    sys.exit(f'address {a:#x} is not loaded')
def L(x): return 'nz' if x == 0 else f'(n{x & 1} {L(x >> 1)})'
# Words holding the near CALL (0x1003d5, 5 bytes) and the entry (0x11e160, 130 bytes).
words = [0x1003d0, 0x1003d8] + [0x11e160 + 8 * i for i in range(17)]
o = ['import PrimeModel', '',
     '# The aligned qwords of resident.elf holding the checkPrime code: the near CALL',
     '# at 0x1003d5 and the 130-byte entry at 0x11e160. Generated from the ELF by',
     '# scripts/kernel/gen-prime-text.py; the build compares them to the ELF.',
     '# pcode r writes these words over an arbitrary data memory r.']
chain = '(mraw r)'
for w in words:
    v = int.from_bytes(bytes(byte(w + k) for k in range(8)), 'little')
    chain = f'(pupd {chain} {L(w)} {L(v)})'
o.append(f'def pcode : (N -> N) -> PrMem := fun (r : N -> N) => {chain}')

W = len(words)
vals = [int.from_bytes(bytes(byte(w + k) for k in range(8)), 'little') for w in words]
cs = ' '.join(f'c{j}' for j in range(W))
o.append('')
o.append('# The code view: the values a memory holds at the code words. Agree m says m')
o.append('# holds the ELF code there. unproj rebuilds a memory from the view alone, and')
o.append('# a fetch at a code pc reads only code words, so it cannot tell them apart.')
for k, w in enumerate(words):
    o.append(f'def pw{k} : N := {L(w)}')
o.append('def PrCT : Type := %type')
o.append(f'def pct : {" -> ".join(["N"] * W)} -> PrCT := %ctor')
o.append(f'def pctRec : forall (C : PrCT -> Type), (forall ({cs} : N), C (pct {cs})) -> forall (t : PrCT), C t := %rec')
o.append('def pproj : PrMem -> PrCT := fun (m : PrMem) => pct ' + ' '.join(f'(pread m pw{k})' for k in range(W)))
body = '(r b)'
for k in reversed(range(W)):
    body = f'(pick N (neq b pw{k}) c{k} {body})'
o.append(f'def punproj : PrCT -> (N -> N) -> PrMem := pctRec (fun (t : PrCT) => (N -> N) -> PrMem) (fun ({cs} : N) (r : N -> N) => mraw (fun (b : N) => {body}))')
o.append('def pcK : PrCT := pct ' + ' '.join(L(v) for v in vals))
o.append('def Agree : PrMem -> Prop := fun (m : PrMem) => Eq PrCT (pproj m) pcK')
o.append('theorem pcode_agree (r : N -> N) : Agree (pcode r) := eq_refl pcK')
o.append('# offB a: the address a is one of the code words. offT k is its suffix from word k.')
o.append(f'def offT{W-1} : N -> Bit := fun (a : N) => neq pw{W-1} a')
for k in reversed(range(W - 1)):
    o.append(f'def offT{k} : N -> Bit := fun (a : N) => orB (neq pw{k} a) (offT{k+1} a)')
o.append('def offB : N -> Bit := offT0')
o.append('theorem or_no_l (x y : Bit) (h : Eq Bit (orB x y) no) : Eq Bit x no :=')
o.append('  bitInd (fun (z : Bit) => Eq Bit (orB z y) no -> Eq Bit z no) (fun (e : Eq Bit yes no) => e) (fun (e : Eq Bit y no) => eq_refl no) x h')
o.append('theorem or_no_r (x y : Bit) (h : Eq Bit (orB x y) no) : Eq Bit y no :=')
o.append('  bitInd (fun (z : Bit) => Eq Bit (orB z y) no -> Eq Bit y no)')
o.append('    (fun (e : Eq Bit yes no) => bitInd (fun (q : Bit) => Eq Bit yes no -> Eq Bit q no) (fun (f : Eq Bit yes no) => f) (fun (f : Eq Bit yes no) => eq_refl no) y e)')
o.append('    (fun (e : Eq Bit y no) => e) x h')
# offS k: from offB a = no, the suffix from k is no.
o.append('theorem offS0 (a : N) (o : Eq Bit (offB a) no) : Eq Bit (offT0 a) no := o')
for k in range(1, W):
    o.append(f'theorem offS{k} (a : N) (o : Eq Bit (offB a) no) : Eq Bit (offT{k} a) no := or_no_r (neq pw{k-1} a) (offT{k} a) (offS{k-1} a o)')
for k in range(W - 1):
    o.append(f'theorem offE{k} (a : N) (o : Eq Bit (offB a) no) : Eq Bit (neq pw{k} a) no := or_no_l (neq pw{k} a) (offT{k+1} a) (offS{k} a o)')
o.append(f'theorem offE{W-1} (a : N) (o : Eq Bit (offB a) no) : Eq Bit (neq pw{W-1} a) no := offS{W-1} a o')
cur = 'h'
for j in reversed(range(W)):
    def arg(k):
        if k < j: return f'(pick N no v (pread m pw{k}))'
        if k == j: return f'(pick N z v (pread m pw{k}))'
        return f'(pick N (neq pw{k} a) v (pread m pw{k}))'
    mot = '(fun (z : Bit) => Eq PrCT (pct ' + ' '.join(arg(k) for k in range(W)) + ') pcK)'
    cur = f'(@eq_subst Bit no (neq pw{j} a) {mot}\n    (eq_symm (offE{j} a o)) {cur})'
o.append('# Writing outside the code words keeps Agree.')
o.append('theorem agree_put (m : PrMem) (a v : N) (h : Agree m) (o : Eq Bit (offB a) no) : Agree (pupd m a v) :=')
o.append('  ' + cur)


pats = [([0xe8,0x86,0xdd,1,0],'call'),([0xb8,0,0,0x60,0],'base'),([0x0f,0x1f,0x44,0,0],'nop'),([0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0],'nop'),
 ([0x48,0xc7,0,0,0,0,0],'first'),([0x48,0x83,0xc0,0x10],'bump'),([0x48,0xc7,0x40,0xf8,0,0,0,0],'second'),([0x48,0x3d,0,0x10,0x60,0],'cmpEnd'),
 ([0x75,0xe5],'again'),([0x48,0xc7,4,0x25,0xe0,1,0x60,0,0x7c,0,0,0],'cursor'),([0xba,0x18,2,0x60,0],'target'),([0x31,0xc0],'zero'),
 ([0x0f,0x1f,0x80,0,0,0,0],'nop'),([0x83,0xc0,1],'inc'),([0x48,0x83,0xc2,0x20],'stride'),([0x89,0xc1],'copy'),([0x83,0xe1,0x0f],'mask'),
 ([0x48,0x8d,0x0c,0x8d,0x40,0,0,0],'lea'),([0x48,0x89,0x4a,0xe0],'store'),([0x83,0xf8,0x10],'cmpCount'),([0x75,0xe3],'back'),([0xbf,0xc0,7,0x10,0],'greeting')]
def dec(pc):
    for bs, op in pats:
        if all(byte(pc + i) == b for i, b in enumerate(bs)): return op, len(bs)
    sys.exit(f'no decode at {pc:#x}')
def nat(k): return 'zero' if k == 0 else f'(succ {nat(k-1)})'
sites = [0x1003d5]
pc = 0x11e160
while pc < 0x11e1e2:
    sites.append(pc); pc += dec(pc)[1]
if pc != 0x11e1e2: sys.exit('entry does not end at 0x11e1e2')
outs = {TARGET: '\n'.join(o) + '\n'}
# Each code site decodes the same way in every memory that agrees on the code words.
# The lemmas are split over files to keep each check near 2 s.
for part in range(5):
    f = ['import PrimeText', '', '# Generated by scripts/kernel/gen-prime-text.py: fetch at each checkPrime code site.']
    for pc in sites[part * 5:(part + 1) * 5]:
        op, n = dec(pc)
        dd = f'(pdsome p{op} {nat(n)})'
        f.append(f'theorem pf_{pc:x} (m : PrMem) (h : Agree m) : Eq PrDec (pfetch m {L(pc)}) {dd} :=')
        f.append(f'  @eq_subst PrCT pcK (pproj m) (fun (t : PrCT) => Eq PrDec (pfetch (punproj t (pread m)) {L(pc)}) {dd}) (@eq_symm PrCT (pproj m) pcK h) (eq_refl {dd})')
    outs[ROOT / f'FormLang/PrimeFetch{"ABCDE"[part]}.form'] = '\n'.join(f) + '\n'

# primeMutation: Check.lean flips bit 0 of the code byte at pc in the aligned word
# and requires the run of n steps to fail. Each mutant table replaces one word of
# pcK; the steps before the flipped byte still decode, the step at it does not.
def dec_in(img, pc):
    for bs, op in pats:
        if all(img(pc + i) == b for i, b in enumerate(bs)): return op, len(bs)
    return None
mf = ['import PrimeStep', '',
      '# Generated by scripts/kernel/gen-prime-text.py: the primeMutation checks of checkPrime.',
      'theorem pstep_bad (s : PrS) (pc : N) (hp : Eq N (pPc s) pc) (hs : Eq Bit (neq pc pSTOP) no) (hf : Eq PrDec (pfetch (pMem s) pc) pdnone) : Eq PrOS (pstep s) prnone :=',
      '  @eq_subst PrDec pdnone (pfetch (pMem s) (pPc s))',
      '    (fun (d : PrDec) => Eq PrOS (pick PrOS (neq (pPc s) pSTOP) prnone (pdRec (fun (d : PrDec) => PrOS) prnone (fun (o : PrOp) (k : Nat) => prsome (pwrap (pact o k s))) d)) prnone)',
      '    (@eq_subst N pc (pPc s) (fun (p : N) => Eq PrDec pdnone (pfetch (pMem s) p)) (eq_symm hp) (eq_symm hf))',
      '    (@eq_subst Bit no (neq (pPc s) pSTOP) (fun (b : Bit) => Eq PrOS (pick PrOS b prnone prnone) prnone)',
      '      (@eq_subst N pc (pPc s) (fun (p : N) => Eq Bit no (neq p pSTOP)) (eq_symm hp) (eq_symm hs)) (eq_refl prnone))']
# (flipped pc, initial state with memory M, Lean step count)
muts = [(0x1003d5, lambda M: f'(prMk {L(0x1003d5)} {M} sp ax cx dx di z)', 'sp ax cx dx di : N) (z : Bit', 1),
        (0x11e199, lambda M: f'(prMk {L(0x11e180)} {M} sp {L(0x600000)} cx dx di z)', 'sp cx dx di : N) (z : Bit', 5),
        (0x11e1d4, lambda M: f'(prMk {L(0x11e1c0)} {M} sp ax cx dx di z)', 'sp ax cx dx di : N) (z : Bit', 6)]
starts = {0x1003d5: 0x1003d5, 0x11e199: 0x11e180, 0x11e1d4: 0x11e1c0}
mf_head = mf
for mi, (mpc, st, binders, nsteps) in enumerate(muts):
    mf = (['import PrimeMut', ''] if mi else mf_head)
    w = mpc - mpc % 8; j = words.index(w)
    mv = vals[j] ^ (256 ** (mpc % 8))
    img = lambda a, mpc=mpc: byte(a) ^ (1 if a == mpc else 0)
    tag = f'{mpc:x}'
    mf.append(f'def pcM{tag} : PrCT := pct ' + ' '.join(L(mv if k == j else v) for k, v in enumerate(vals)))
    rep = ' '.join(L(mv) if k == j else f'c{k}' for k in range(W))
    mf.append(f'theorem mag{tag} (m : PrMem) (h : Agree m) : Eq PrCT (pproj (pupd m pw{j} {L(mv)})) pcM{tag} :=')
    mf.append(f'  @eq_congr PrCT PrCT (pproj m) pcK (pctRec (fun (t : PrCT) => PrCT) (fun ({cs} : N) => pct {rep})) h')
    pc = starts[mpc]; steps = []
    while True:
        dc = dec_in(img, pc)
        if dc is None: break
        steps.append((pc, dc)); pc += dc[1]
    if len(steps) + 1 != nsteps:
        sys.exit(f'mutation {mpc:#x} fails at step {len(steps)+1}, expected {nsteps}')
    bad = pc
    for q, dc in steps + [(bad, None)]:
        dd = '(pdsome p%s %s)' % (dc[0], nat(dc[1])) if dc else 'pdnone'
        mf.append(f'theorem pm{tag}_{q:x} (m : PrMem) (h : Eq PrCT (pproj m) pcM{tag}) : Eq PrDec (pfetch m {L(q)}) {dd} :=')
        mf.append(f'  @eq_subst PrCT pcM{tag} (pproj m) (fun (t : PrCT) => Eq PrDec (pfetch (punproj t (pread m)) {L(q)}) {dd}) (@eq_symm PrCT (pproj m) pcM{tag} h) (eq_refl {dd})')
    M = f'(pupd m pw{j} {L(mv)})'
    S = [st(M)]
    for q, dc in steps: S.append(f'(pwrap (pact p{dc[0]} {nat(dc[1])} {S[-1]}))')
    hh = f'(mag{tag} m hA)'
    k = len(steps)
    proof = (f'@eq_congr PrOS PrOS (pstep {S[k]}) prnone (fun (o : PrOS) => proBind o (prun zero)) '
             f'(pstep_bad {S[k]} {L(bad)} (eq_refl {L(bad)}) (eq_refl no) (pm{tag}_{bad:x} (pMem {S[k]}) {hh}))')
    for i in reversed(range(k)):
        q, dc = steps[i]; r = nat(k - i)
        proof = (f'@eq_trans PrOS (prun (succ {r}) {S[i]}) (prun {r} {S[i+1]}) prnone '
                 f'(prun_step {r} {S[i]} {S[i+1]} (pstep_at {S[i]} {L(q)} p{dc[0]} {nat(dc[1])} (eq_refl {L(q)}) (eq_refl no) (pm{tag}_{q:x} (pMem {S[i]}) {hh}))) ({proof})')
    mf.append(f'# Flipping bit 0 of the byte at {mpc:#x} makes the {nsteps}-step run fail.')
    mf.append(f'theorem prime_mut_{tag} (m : PrMem) ({binders}) (hA : Agree m) : Eq PrOS (prun {nat(nsteps)} {S[0]}) prnone :=')
    mf.append('  ' + proof)
    outs[ROOT / f'FormLang/PrimeMut{"" if mi == 0 else "BC"[mi-1]}.form'] = '\n'.join(mf) + '\n'
for path, text in outs.items():
    if args.check:
        if not path.exists() or path.read_text() != text: sys.exit(f'{path.name} is stale for this ELF')
    else:
        path.write_text(text)
