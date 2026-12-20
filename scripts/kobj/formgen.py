"""Generate FormLang/K{Clone,Store,Packet,OwnedMap}Emit.form.

Each template is the word list of kaAsm (compile STMT) with its parameters
abstracted. The generator only guesses the template from a Form --eval with
placeholder parameters (param i = 1000 * i). The emitted *_img theorems
recheck every word symbolically by conversion, so a wrong guess cannot pass.

usage: python3 -B scripts/kobj/formgen.py   (rewrites the four Emit files)
"""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
P = 1000
CHUNK = 26

# Per module: (file, import, prefix, templates, instances, header).
# template: (name, expression over a1..a7, LHS expression for img theorem)
# instance: (symbol, template, [7 N params], [7 (Nat expr, val proof)], Lean-side LHS)
Z = ('zero', None)


def nat_lit(k: int) -> str:
    return 'zero' if k == 0 else f'(succ {nat_lit(k - 1)})'


MODULES = [
    dict(
        file='KCloneEmit', imp=['KAdmissionEmit', 'KCloneStmt'], pre='kce',
        doc='KClone.code cap (FormLang/Sys/KClone.lean) as ISA words. Parameter 1 is cap.',
        templates=[('clone', 'kcCode a1')],
        instances=[
            # Emit.lean: KClone.code (0x200000 / 8) = code (2^18).
            ('clone_arena', 'clone', ['(pow2N kce18)'],
             [('(pow2 kce18)', '(kval_pow2N kce18)')], 'kcCode (pow2 kce18)'),
        ],
        extra='def kce18 : Nat := add eight (add eight two)\n',
    ),
    dict(
        file='KStoreEmit', imp=['KAdmissionEmit', 'KStoreStmt'], pre='kse',
        doc='KStore.code g (FormLang/Sys/KStore.lean) as ISA words. Parameters: 1 base = 64 * owner, 2 owner, 3 limit; one template per writable bit.',
        templates=[('w', 'compile (ksSyscallG a1 a2 a3 yes)'), ('r', 'compile (ksSyscallG a1 a2 a3 no)')],
        instances=[
            ('store_parent', 'w', ['(kaBin (ksBase zero))', '(kaBin zero)', '(kaBin ks64)'],
             [('(ksBase zero)', '(val_bin (ksBase zero))'), ('zero', '(val_bin zero)'), ('ks64', '(val_bin ks64)')],
             'ksCode zero ks64 yes'),
            ('store_child', 'w', ['(kaBin (ksBase one))', '(kaBin one)', '(kaBin ks64)'],
             [('(ksBase one)', '(val_bin (ksBase one))'), ('one', '(val_bin one)'), ('ks64', '(val_bin ks64)')],
             'ksCode one ks64 yes'),
        ],
        extra='',
    ),
    dict(
        file='KPacketEmit', imp=['KAdmissionEmit', 'KPacketStmt'], pre='kpe',
        doc='KPacket.code p (FormLang/Sys/KPacket.lean) as ISA words. Parameters: 1 clamp min 1500 (min src.size dst.size), 2 src.base, 3 dst.base.',
        templates=[('t', 'compile (kpTransferG a1 a2 a3)')],
        instances=[
            # Emit.lean channel: src (273, 256, 8), dst (263, 264, 8).
            ('send_child', 't',
             ['(kaBin (kpClamp (val kpeS8) (val kpeS8)))', '(nadd (nmul (pow2N (add eight four)) kpeSO) kpeSF)',
              '(nadd (nmul (pow2N (add eight four)) kpeDO) kpeDF)'],
             [('(kpClamp (val kpeS8) (val kpeS8))', '(val_bin (kpClamp (val kpeS8) (val kpeS8)))'),
              ('(kpBase (val kpeSO) (val kpeSF))', 'kpe_vsb'), ('(kpBase (val kpeDO) (val kpeDF))', 'kpe_vdb')],
             'kpCode (val kpeSO) (val kpeSF) (val kpeS8) (val kpeDO) (val kpeDF) (val kpeS8)'),
        ],
        extra='',  # filled below
    ),
    dict(
        file='KOwnedMapEmit', imp=['KAdmissionEmit', 'KOwnedMapStmt'], pre='kme',
        doc='KOwnedMap.code i put (FormLang/Sys/KOwnedMap.lean) as ISA words. Parameters: 1 i, 2 lo i, 3 root i, 4 limit - 1 (binary kaM1N); one template per put bit.',
        templates=[('p', 'compile (komProgramG a1 a2 a3 a4 yes)'), ('d', 'compile (komProgramG a1 a2 a3 a4 no)')],
        instances=[
            (f'frame_{n}', t, [f'(kaBin {i})', f'(kaBin (komLo {i}))', f'(kaBin (komRoot {i}))', 'kaM1N'],
             [(i, f'(val_bin {i})'), (f'(komLo {i})', f'(val_bin (komLo {i}))'), (f'(komRoot {i})', f'(val_bin (komRoot {i}))'),
              ('(natSub komLimit one)', 'v_m1')],
             f'komCode {i} {b}')
            for n, t, i, b in [('parent', 'p', 'zero', 'yes'), ('child', 'p', 'one', 'yes'), ('drop', 'd', 'one', 'no')]
        ],
        extra='',
    ),
]


def bits_n(k: int) -> str:
    return 'nz' if k == 0 else f'(n{k & 1} {bits_n(k >> 1)})'


MODULES[2]['extra'] = ''.join([
    f'def kpeS8 : N := {bits_n(8)}\n',
    f'def kpeSO : N := {bits_n(273)}\n', f'def kpeSF : N := {bits_n(256)}\n',
    f'def kpeDO : N := {bits_n(263)}\n', f'def kpeDF : N := {bits_n(264)}\n',
    'theorem kpe_vb (o f : N) : Eq Nat (val (nadd (nmul (pow2N (add eight four)) o) f)) (kpBase (val o) (val f)) :=\n'
    '  v_add (nmul (pow2N (add eight four)) o) f (mul kp4096 (val o)) (val f)\n'
    '    (v_mul (pow2N (add eight four)) o kp4096 (val o) (kval_pow2N (add eight four)) (eq_refl (val o))) (eq_refl (val f))\n',
    'theorem kpe_vsb : Eq Nat (val (nadd (nmul (pow2N (add eight four)) kpeSO) kpeSF)) (kpBase (val kpeSO) (val kpeSF)) := kpe_vb kpeSO kpeSF\n',
    'theorem kpe_vdb : Eq Nat (val (nadd (nmul (pow2N (add eight four)) kpeDO) kpeDF)) (kpBase (val kpeDO) (val kpeDF)) := kpe_vb kpeDO kpeDF\n',
])

TOKEN = re.compile(r'\(|\)|[A-Za-z0-9_]+')


def nlist(text: str):
    """Iterative parse of (cons W (cons W ... nil)) with unary words."""
    toks = TOKEN.findall(text)
    out = []
    stack = []  # open-paren heads
    cur = None
    for tok in toks:
        if tok == '(':
            stack.append(None)
        elif tok == ')':
            head = stack.pop()
            if head == 'word':
                out.append(cur)
        elif stack and stack[-1] is None:
            stack[-1] = tok
            if tok == 'succ' and len(stack) >= 2 and stack[-2] == 'cons':
                stack[-1] = 'word'
                cur = 1
            elif tok == 'succ':
                cur += 1
            elif tok != 'cons':
                sys.exit(f'unexpected {tok}')
        elif tok == 'zero' and stack and stack[-1] == 'cons':
            out.append(0)
        elif tok not in ('zero', 'nil'):
            sys.exit(f'unexpected {tok}')
    return out


def evaluate(tmp: Path, imports, expr: str):
    ps = ' '.join(f'(mul kxP {nat_lit(i)})' for i in range(1, 8))
    mod = tmp / 'KObjGen.form'
    mod.write_text(''.join(f'import {i}\n' for i in imports) +
                   'def kxP : Nat := mul (add five five) (mul (add five five) (add five five))\n'
                   f'def kxF : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> NList := fun (a1 a2 a3 a4 a5 a6 a7 : Nat) => kaAsm ({expr})\n'
                   f'def kxZ : NList := kxF {ps}\n', encoding='ascii')
    r = subprocess.run([str(ROOT / 'form'), '--eval', str(mod), 'kxZ'], capture_output=True, text=True)
    if r.returncode != 0 or not r.stdout.startswith('('):
        sys.exit(r.stdout + r.stderr)
    return nlist(r.stdout)


def gen(m, tmp: Path) -> str:
    pre = m['pre']
    out = [f'import {i}\n' for i in m['imp']]
    out.append(f'\n# Generated by scripts/kobj/formgen.py. {m["doc"]}\n'
               '# The *_img theorems recheck every word by conversion; *_sound ties the\n'
               '# binary instance evaluated for the reference .bin to the Lean Emit.lean call.\n')
    out.append(m['extra'])
    tmpl = {}
    maxk = 0
    for name, expr in m['templates']:
        ws = evaluate(tmp, m['imp'], expr)
        es = []
        for w in ws:
            i, k = divmod(w, P)
            es.append((i, k))
            maxk = max(maxk, k)
        tmpl[name] = (expr, es)
    for k in range(maxk + 1):
        out.append(f'def {pre}C{k} : Nat := {"zero" if k == 0 else f"succ {pre}C{k - 1}"}\n')
    for name, (expr, es) in tmpl.items():
        chunks = [es[i:i + CHUNK] for i in range(0, len(es), CHUNK)] or [[]]
        for j in reversed(range(len(chunks))):
            tail = 'wnil' if j == len(chunks) - 1 else f'{pre}W_{name}_{j + 1}'
            body = tail
            for i, k in reversed(chunks[j]):
                e = f'(wk {pre}C{k})' if i == 0 else f'(wp{i} {nat_lit(k) if k < 3 else pre + "C" + str(k)})'
                body = f'(wcons {e} {body})'
            out.append(f'def {pre}W_{name}_{j} : WEL := {body}\n')
        a = 'a1 a2 a3 a4 a5 a6 a7'
        out.append(f'theorem {pre}_img_{name} ({a} : Nat) : Eq NList (kaAsm ({expr})) (mapU {a} {pre}W_{name}_0) :=\n'
                   f'  eq_refl (mapU {a} {pre}W_{name}_0)\n')
    for sym, t, ns, vs, lhs in m['instances']:
        ns = ns + ['nz'] * (7 - len(ns))
        vs = vs + [Z] * (7 - len(vs))
        vs = [(e, p if p else '(eq_refl zero)') for e, p in vs]
        expr = tmpl[t][0]
        cs = [e for e, _ in vs]
        sub = expr
        for i in range(7, 0, -1):
            sub = sub.replace(f'a{i}', cs[i - 1])
        W = f'{pre}W_{t}_0'
        nsj = ' '.join(ns)
        vals = ' '.join(f'(val {n})' for n in ns)
        csj = ' '.join(cs)
        s = sym.replace('_', '')
        out.append(f'def {pre}Bin_{s} : BL := mapB {nsj} {W}\n')
        out.append(
            f'theorem {pre}_sound_{s} : Eq NList (blVal {pre}Bin_{s}) (kaAsm ({lhs})) :=\n'
            f'  @eq_trans NList (blVal {pre}Bin_{s}) (mapU {vals} {W}) (kaAsm ({lhs}))\n'
            f'    (map_val {nsj} {W})\n'
            f'    (@eq_trans NList (mapU {vals} {W}) (mapU {csj} {W}) (kaAsm ({lhs}))\n'
            f'      (mapU_cong {vals} {csj} {W} {" ".join(p for _, p in vs)})\n'
            f'      (@eq_symm NList (kaAsm ({sub})) (mapU {csj} {W}) ({pre}_img_{t} {csj})))\n')
    return ''.join(out)


def main() -> None:
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        for src in (ROOT / 'FormLang').glob('*.form'):
            shutil.copy(src, tmp)
        for m in MODULES:
            text = gen(m, tmp)
            (ROOT / 'FormLang' / f'{m["file"]}.form').write_text(text, encoding='ascii')
            (tmp / f'{m["file"]}.form').write_text(text, encoding='ascii')
            print('wrote', m['file'])


if __name__ == '__main__':
    main()
