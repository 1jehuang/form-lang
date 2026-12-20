"""Generate FormLang/KBufferSafe.form: Lean KBuffer.prefix_safe in Form.

The code image kbsL j is written out instruction by instruction and pinned
to kbCode j by eq_refl, so every per-pc obligation is about the real
compiled program. Each obligation proof is a term emitted from the
invariant table below and checked by Form; this script only prints terms.

usage: python3 -B scripts/kbuffer/safegen.py
"""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

# (kind, args) in program order; branch/jump offsets are relative.
CODE = [
    ('ib', 'li kc16 zero'), ('ib', 'li kc17 (kbRow j)'), ('ib', 'ld kc18 kc17'), ('bz', 'kc18', 29),
    ('ib', 'li kc19 kb256'), ('ib', 'isub kc20 kc19 one'), ('bz', 'kc20', 17), ('ib', 'li kc21 (kbBase j)'),
    ('ib', 'iadd kc21 kc21 one'), ('ib', 'li kc20 one'), ('bz', 'zero', 10), ('ib', 'isub kc18 zero kc20'),
    ('bz', 'kc18', 2), ('jmp', 6), ('ib', 'isub kc19 kc19 two'), ('bz', 'kc19', 4),
    ('ib', 'stw b1 kc21 two'), ('ib', 'iadd kc16 two kc20'), ('jmp', 1), ('jmp', 3),
    ('ib', 'ldw b1 kc16 kc21'), ('ib', 'iadd kc16 kc16 kc20'), ('jmp', 1), ('bz', 'kc16', 2),
    ('jmp', 7), ('ib', 'li kc19 (add (kbRow j) one)'), ('ib', 'ld kc20 kc19'), ('ib', 'ld kc18 kc17'),
    ('ib', 'iadd kc20 kc20 kc18'), ('ib', 'st kc19 kc20'), ('ib', 'st kc17 kc16'), ('jmp', 1),
]
N = len(CODE)


def n(k):
    return f'kbs{k}'


def ins(k):
    c = CODE[k]
    if c[0] == 'ib':
        return f'(ib ({c[1]}))'
    if c[0] == 'bz':
        return f'(bz {c[1]} (ofNat {n(c[2])}))'
    return f'(jmp (ofNat {n(c[1])}))'


# Invariant fields: (guard on pc m, statement over s).
FIELDS = [
    (lambda m: True, 'Eq Nat (sregs s one) i'),
    (lambda m: m >= 2, 'Eq Nat (sregs s kc17) (kbRow j)'),
    (lambda m: m == 5, 'Eq Nat (sregs s kc19) kb256'),
    (lambda m: m == 6, 'Eq Nat (sregs s kc20) (natSub kb256 i)'),
    (lambda m: 7 <= m <= 22, 'Lt i kb256'),
    (lambda m: m == 8, 'Eq Nat (sregs s kc21) (kbBase j)'),
    (lambda m: 9 <= m <= 22, 'Eq Nat (sregs s kc21) (add (kbBase j) i)'),
    (lambda m: 26 <= m <= 30, 'Eq Nat (sregs s kc19) (add (kbRow j) one)'),
]
GUARDS = [
    None,
    'leb two M',
    f'beq M {n(5)}',
    f'beq M {n(6)}',
    f'andB (leb {n(7)} M) (leb M {n(22)})',
    f'beq M {n(8)}',
    f'andB (leb {n(9)} M) (leb M {n(22)})',
    f'andB (leb {n(26)} M) (leb M {n(30)})',
]


def field(k, m, m2, nz):
    """Proof of field k at pc m2, after the instruction at pc m."""
    guard, _ = FIELDS[k]
    if not guard(m2):
        return 'truth'
    h = f'(ki_{k + 1} j i (ofNat {n(m)}) s h)'
    if k == 1 and m2 == 2:
        return 'eq_refl (kbRow j)'
    if k == 2 and m2 == 5:
        return 'eq_refl kb256'
    if k == 3 and m2 == 6:
        return f'kbs_sub (sregs s kc19) (sregs s one) kb256 i (ki_3 j i (ofNat {n(m)}) s h) (ki_1 j i (ofNat {n(m)}) s h)'
    if k == 4 and m2 == 7:
        assert nz
        return f'kbs_lt i (sregs s kc20) (ki_4 j i (ofNat {n(m)}) s h) (kbs_nz (sregs s kc20) nz)'
    if k == 5 and m2 == 8:
        return 'eq_refl (kbBase j)'
    if k == 6 and m2 == 9:
        return f'kbs_add (sregs s kc21) (sregs s one) (kbBase j) i (ki_6 j i (ofNat {n(m)}) s h) (ki_1 j i (ofNat {n(m)}) s h)'
    if k == 7 and m2 == 26:
        return 'eq_refl (add (kbRow j) one)'
    assert guard(m), (k, m, m2)
    return h


def mk(m, m2, st, nz=False):
    fs = ' '.join(f'({field(k, m, m2, nz)})' for k in range(len(FIELDS)))
    return f'ki_mk j i (ofNat {n(m2)}) {st} {fs}'


def safe(m):
    c = CODE[m]
    if c[0] != 'ib':
        return 'truth'
    op, *a = c[1].split()
    hm = f'j i (ofNat {n(m)}) s h'
    if op in ('ld', 'st'):
        reg = a[1] if op == 'ld' else a[0]
        P = 'Eq Nat (sregs s REG) (kbRow j)'.replace('REG', reg)
        Q = 'Eq Nat (sregs s REG) (add (kbRow j) one)'.replace('REG', reg)
        if reg == 'kc17':
            return f'fun (R : Prop) (l : {P} -> R) (r : {Q} -> R) => l (ki_2 {hm})'
        assert reg == 'kc19'
        return f'fun (R : Prop) (l : {P} -> R) (r : {Q} -> R) => r (ki_8 {hm})'
    if op in ('ldw', 'stw'):
        assert a[0] == 'b1'
        return (f'@and_intro (Eq SW b1 b1) (And (Lt i kb256) (Eq Nat (sregs s kc21) (add (kbBase j) i))) (eq_refl b1) '
                f'(@and_intro (Lt i kb256) (Eq Nat (sregs s kc21) (add (kbBase j) i)) (ki_5 {hm}) (ki_7 {hm}))')
    return 'truth'


def step(m):
    c = CODE[m]
    I = ins(m)
    out = f'(KInv j i (stepPc {I} (ofNat {n(m)}) s) (stepSt {I} s))'
    if c[0] == 'ib':
        nxt = mk(m, m + 1, f'(stepSt {I} s)')
    elif c[0] == 'jmp':
        nxt = mk(m, m + c[1], 's')
    else:
        b = f'(beq (sregs s {c[1]}) zero)'
        nxt = (f'kbs_pick j i {b} (intAdd (ofNat {n(m)}) (ofNat {n(c[2])})) (intAdd (ofNat {n(m)}) ione) s\n'
               f'        (fun (y : Same {b} yes) => {mk(m, m + c[2], "s")})\n'
               f'        (fun (nz : Same {b} no) => {mk(m, m + 1, "s", nz=True)})')
    return (f'theorem kbs_g{m} (j i : Nat) : KStepN j i {n(m)} {I} :=\n'
            f'  fun (s : MSt) (h : KInv j i (ofNat {n(m)}) s) =>\n'
            f'    @and_intro (KSafe j i s {I}) {out}\n'
            f'      ({safe(m)})\n'
            f'      ({nxt})\n')


def main():
    o = []
    w = o.append
    w((ROOT / 'scripts/kbuffer/KBufferSafe.head.form').read_text())
    for k in range(N + 1):
        w(f'def {n(k)} : Nat := {"zero" if k == 0 else "succ " + n(k - 1)}\n')
    lst = 'inil'
    for k in reversed(range(N)):
        lst = f'icons {ins(k)} ({lst})' if k < N - 1 else f'icons {ins(k)} {lst}'
    w(f'def kbsL : Nat -> IList := fun (j : Nat) =>\n  {lst}\n')
    w('theorem kbs_lit (j : Nat) : Eq IList (kbsL j) (kbCode j) := eq_refl (kbsL j)\n')
    # KInv: Church-encoded conjunction of the eight guarded fields.
    fl = [f if g is None else f'kbP ({g.replace("M", "(toNat pc)")}) ({f})' for g, (_, f) in zip(GUARDS, FIELDS)]
    w('def KInv : Nat -> Nat -> Int -> MSt -> Prop := fun (j i : Nat) (pc : Int) (s : MSt) =>\n'
      '  forall (R : Prop), (' + ' -> '.join(f'({x})' for x in fl) + ' -> R) -> R\n')
    xs = ' '.join(f'(x{k + 1} : {x})' for k, x in enumerate(fl))
    args = ' '.join(f'x{k + 1}' for k in range(len(fl)))
    w(f'theorem ki_mk (j i : Nat) (pc : Int) (s : MSt) {xs} : KInv j i pc s :=\n'
      f'  fun (R : Prop) (f : ' + ' -> '.join(f'({x})' for x in fl) + f' -> R) => f {args}\n')
    for k, x in enumerate(fl):
        w(f'theorem ki_{k + 1} (j i : Nat) (pc : Int) (s : MSt) (h : KInv j i pc s) : {x} :=\n'
          f'  h ({x}) (fun {xs} => x{k + 1})\n')
    w((ROOT / 'scripts/kbuffer/KBufferSafe.mid.form').read_text())
    for m in range(N):
        w(step(m))
    cov = f'kbs_nil (KStepN j i) {n(N)}'
    t = 'inil'
    sub = {}
    for k in reversed(range(N)):
        sub[k + 1] = t
        t = f'(icons {ins(k)} {t})'
    for k in reversed(range(N)):
        cov = f'kbs_cons (KStepN j i) {n(k)} {ins(k)} {sub[k + 1]} (kbs_g{k} j i)\n    ({cov})'
    w(f'theorem kbs_cov0 (j i : Nat) : CovK (KStepN j i) zero (kbsL j) :=\n  {cov}\n')
    w((ROOT / 'scripts/kbuffer/KBufferSafe.tail.form').read_text())
    (ROOT / 'FormLang/KBufferSafe.form').write_text(''.join(o))


if __name__ == '__main__':
    main()
