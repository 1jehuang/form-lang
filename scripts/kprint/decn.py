#!/usr/bin/env python3
# Generate FormLang/KPrintDecN.form: decn_pre.form plus the kcParse mirror chain.
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sexp import tok, parse, emit

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
src = open(ROOT + '/FormLang/KPrintCaller.form').read()
i = src.index('def kcParse '); j = src.index('def kcDecode')
tree, _ = parse(tok('(' + src[i:j].split(':=', 1)[1] + ')'))
body = tree[0][2]

def subst(x, a, b):
    if isinstance(x, str): return b if x == a else x
    if isinstance(x, tuple): return (x[0], x[1], subst(x[2], a, b))
    return [subst(y, a, b) for y in x]

def nat(x):  # Nat-side term at pc := val pc
    return emit(subst(x, 'pc', ['val', 'pc']))

def big(x):
    """(N term, proof of Eq Nat (val N) natside)."""
    if x == 'zero': return 'nz', '(eq_refl zero)'
    if x == 'pc': return 'pc', '(eq_refl (val pc))'
    if isinstance(x, list) and x[0] == 'val': return emit(x[1]), '(eq_refl %s)' % emit(x)
    if isinstance(x, list) and x[0] == 'bt': return '(bn %s)' % emit(x[1]), '(hb %s)' % emit(x[1])
    if isinstance(x, list) and x[0] == 'add':
        (a, pa), (b, pb) = big(x[1]), big(x[2])
        return '(bnPlus %s %s)' % (a, b), '(kd_vadd %s %s %s %s %s %s)' % (a, b, nat(x[1]), nat(x[2]), pa, pb)
    if isinstance(x, list) and x[0] == 'ksLe32':
        r = [big(y) for y in x[1:]]
        return ('(ksLe32N %s)' % ' '.join(a for a, _ in r),
                '(kd_vle32 %s %s %s)' % (' '.join(a for a, _ in r), ' '.join(nat(y) for y in x[1:]), ' '.join(p for _, p in r)))
    raise Exception('big: %s' % emit(x))

def limit(x):
    if x == 'kc256': return 'kd256', 'kd128', '(eq_refl kc256)', 'kd_h256'
    if x == ['pow2', 'kc32']: return 'kdL32', 'kdH32', 'kd_l32', 'kd_hl32'
    raise Exception('limit: %s' % emit(x))

def onat(x):
    if x[0] == 'kcRel':
        (b, pb), (f, pf) = big(x[1]), big(x[2]); L, H, pl, ph = limit(x[3])
        return ('(kcRelN %s %s %s %s)' % (b, f, L, H),
                '(kd_rel %s %s %s %s %s %s %s %s %s %s %s)' % (b, f, L, H, nat(x[1]), nat(x[2]), nat(x[3]), pb, pf, pl, ph))
    if x[0] == 'kcBelow':
        (f, pf) = big(x[1]); L, H, pl, ph = limit(x[2])
        return ('(kcBelowN %s %s %s)' % (f, L, H),
                '(kd_below %s %s %s %s %s %s %s %s)' % (f, L, H, nat(x[1]), nat(x[2]), pf, pl, ph))
    raise Exception('onat: %s' % emit(x))

def act(x):
    if x == 'kca_finish': return 'kcn_finish', '(eq_refl kca_finish)'
    h = x[0]
    if h == 'kca_clobber': return '(kcn_clobber %s)' % emit(x[1]), '(eq_refl %s)' % emit(x)
    if h in ('kca_store', 'kca_lea'):
        a, p = big(x[1])
        return '(%s %s)' % (h.replace('kca_', 'kcn_'), a), '(@eq_congr Nat KcAction (val %s) %s %s %s)' % (a, nat(x[1]), h, p)
    raise Exception('act: %s' % emit(x))

def opt(x):
    """(N term, proof of KdR N natside)."""
    h = x[0]
    if h == 'pick':
        assert x[1] == ['Option', 'KcInsn']
        (a, pa), (b, pb) = opt(x[3]), opt(x[4])
        return ('(pick (Option KcInsnN) %s %s %s)' % (nat(x[2]), a, b),
                '(kd_pr %s %s %s %s %s %s %s)' % (nat(x[2]), a, b, nat(x[3]), nat(x[4]), pa, pb))
    if h == 'kcG':
        a, pa = opt(x[2])
        return '(kcGN %s %s)' % (nat(x[1]), a), '(kd_g %s %s %s %s)' % (nat(x[1]), a, nat(x[2]), pa)
    if h == 'none': return '(none KcInsnN)', 'kd_none'
    if h == 'some':
        ins = x[2]; assert ins[0] == 'kcinsn'
        a, pa = act(ins[2])
        return '(some KcInsnN (kcinsnN %s %s))' % (nat(ins[1]), a), '(kd_some %s %s %s %s)' % (nat(ins[1]), a, nat(ins[2]), pa)
    if h == 'kcMapN':
        o, po = onat(x[1]); f = x[2]
        if isinstance(f, list) and len(f) == 1: f = f[0]
        assert isinstance(f, tuple) and f[1] == ['k : Nat']
        ins = f[2]; assert ins[0] == 'kcinsn'
        ac = ins[2]; assert ac[-1] == 'k'
        acn = [ac[0].replace('kca_', 'kcn_')] + ac[1:]
        fN = '(fun (k : N) => (kcinsnN %s %s))' % (nat(ins[1]), emit(acn))
        fV = '(fun (k : N) => eq_refl (kcinsn %s %s))' % (nat(ins[1]), emit(ac[:-1] + [['val', 'k']]))
        return ('(kcMapNN %s %s)' % (o, fN),
                '(kd_map %s %s %s %s %s %s)' % (o, nat(x[1]), po, fN, nat(f), fV))
    if h == 'kcReadSlot':
        f, pf = big(x[3]); L, H, pl, ph = limit(x[4])
        return ('(kcReadSlotN %s %s %s %s %s)' % (nat(x[1]), nat(x[2]), f, L, H),
                '(kd_slot %s %s %s %s %s %s %s %s %s %s)' % (nat(x[1]), nat(x[2]), f, L, H, nat(x[3]), nat(x[4]), pf, pl, ph))
    raise Exception('opt: %s' % emit(x))

chain = []
k = body
while isinstance(k, list) and k[0] == 'pick':
    chain.append((k[2], k[3])); k = k[4]
assert k == ['none', 'KcInsn']
n = len(chain)
NS = 'fun (pc : Nat) (hv : Nat -> Bit) (bt : Nat -> Nat) =>'
TS = 'Nat -> (Nat -> Bit) -> (Nat -> Nat) -> Option KcInsn'
NN = 'fun (pc : N) (hv : Nat -> Bit) (bt : Nat -> Nat) (bn : Nat -> N) =>'
TN = 'N -> (Nat -> Bit) -> (Nat -> Nat) -> (Nat -> N) -> Option KcInsnN'
HY = '(pc : N) (hv : Nat -> Bit) (bt : Nat -> Nat) (bn : Nat -> N) (hb : forall (i : Nat), Eq Nat (val (bn i)) (bt i))'
out = [open(os.path.dirname(os.path.abspath(__file__)) + '/decn_pre.form').read().rstrip('\n')]
out.append('# The kcParse chain, one suffix per first-match case (kdS: Nat, kdT: N).')
out.append('def kdS%d : %s := %s none KcInsn' % (n, TS, NS))
out.append('def kdT%d : %s := %s none KcInsnN' % (n, TN, NN))
out.append('theorem kd_t%d %s : KdR (kdT%d pc hv bt bn) (kdS%d (val pc) hv bt) := kd_none' % (n, HY, n, n))
for idx in range(n - 1, -1, -1):
    c, t = chain[idx]
    tn, pt = opt(t)
    out.append('def kdS%d : %s := %s pick (Option KcInsn) %s %s (kdS%d pc hv bt)' % (idx, TS, NS, emit(c), emit(t), idx + 1))
    # Guard each case with a function-valued pick: the checker then unfolds only the taken branch.
    ce, el = emit(c), '(kdT%d pc hv bt bn)' % (idx + 1)
    lam = lambda x: '(fun (p : N) => %s)' % re.sub(r'\bpc\b', 'p', x)
    out.append('def kdT%d : %s := %s pick (N -> Option KcInsnN) %s %s %s pc' % (idx, TN, NN, ce, lam(tn), lam(el)))
    out.append('theorem kd_t%d %s : KdR (kdT%d pc hv bt bn) (kdS%d (val pc) hv bt) :=\n  @eq_subst (Option KcInsnN) (pick (Option KcInsnN) %s %s %s) (kdT%d pc hv bt bn) (fun (z : Option KcInsnN) => KdR z (kdS%d (val pc) hv bt)) (kd_pk %s %s %s pc)\n  (kd_pr %s %s (kdT%d pc hv bt bn) %s (kdS%d (val pc) hv bt) %s (kd_t%d pc hv bt bn hb))'
               % (idx, HY, idx, idx, ce, tn, el, idx, idx, ce, lam(tn), lam(el), nat(c), tn, idx + 1, nat(t), idx + 1, pt, idx + 1))
out.append('def kcParseN : %s := kdT0' % TN)
out.append('# The mirror decodes exactly what kcParse decodes.')
out.append('theorem kd_parse %s : KdR (kcParseN pc hv bt bn) (kcParse (val pc) hv bt) := kd_t0 pc hv bt bn hb' % HY)
open(ROOT + '/FormLang/KPrintDecN.form', 'w').write('\n'.join(out) + '\n')
print('cases', n)
