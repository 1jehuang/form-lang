import sys
sys.path.insert(0, sys.argv[1])
from gen2 import nest, proj, intro
def L(xs):
    t='kanil'
    for x in reversed(xs): t=f'(kacons {x} {t})'
    return t
def LL(xs):
    t='kllnil'
    for x in reversed(xs): t=f'(kllcons {x} {t})'
    return t
p='p'; p1=f'(add {p} one)'; p2=f'(add {p} two)'
old='(pick Nat res ka18 one)'
li=lambda d,k: f'(li {d} {k})'; ld=lambda a,b: f'(ld {a} {b})'; sub=lambda d,a,b: f'(isub {d} {a} {b})'
blocks=[
 [li('ka17','CUR'),ld('ka17','ka17'),li('ka18','rt'),sub('ka16','ka17','ka18')],
 [sub('ka16','ka18','ka17')],
 [li('ka17',p),ld('ka17','ka17'),li('ka18','bf'),sub('ka16','ka17','ka18')],
 [sub('ka16','ka18','ka17')],
 [li('ka17',p1),ld('ka17','ka17'),sub('ka16','ka17','zero')],
 [sub('ka16','zero','ka17')],
 [li('ka18','m1'),sub('ka16','zero','ka18')],
 [li('ka18','one'),sub('ka16','ka18','one')],
 [li('ka17',p2),ld('ka17','ka17'),li('ka18','zero'),sub('ka16','ka17',old)],
 [sub('ka16',old,'ka17')],
 [li('ka17','rw'),ld('ka17','ka17'),li('ka18','mw'),sub('ka16','ka17','ka18')],
 [li('ka18','pe'),ld('ka18','ka18'),sub('ka19','ka17','ka18'),sub('ka16','one','ka19')],
]
W=lambda q: L([li('ka17',q),li('ka16','(kAfter op)'),f'(st ka17 ka16)',li('ka17',f'(add {q} one)'),li('ka18','(pick Nat (kIsFin op) one zero)'),
  '(iadd ka16 zero ka18)','(st ka17 ka16)',li('ka17',f'(add {q} two)'),li('ka18','zero'),'(st ka17 (pick Nat (kIsFin op) ka18 one))',li('ka16','one')])
T='(t : Nat) (b : Bit) (op : KOp)'
o=[]
o.append(f'''
# The twelve guard blocks. Each ends in one saturating difference in r16.
# The two word-size constants are parameters so that no proof reduces a
# saturating difference against 2^64 in unary. checks fixes them.
# Addresses are parameters too (the row base is 4*65536+64 in unary).
def checksA : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bit -> KBLL := fun (rt p rw pe bf m1 mw : Nat) (res : Bit) =>
  {LL([L(x) for x in blocks])}
def checks : Nat -> Bit -> KOp -> KBLL := fun {T} =>
  checksA (rec t) (kaslot t b) (row t) (add (kaslot t (notB b)) two) (kBefore op) (natSub maxWord one) maxWord (kIsRes op)
def writeSlot : Nat -> KOp -> Stmt := fun (q : Nat) (op : KOp) => chain {W('q')}
# Statement model for the specialized Form template. The result is in r16.
def transition : Nat -> Bit -> KOp -> Stmt := fun {T} => guards (checks t b op) (writeSlot (kaslot t b) op)
''')
PAA='(PassAtG m1 mw (smem s CUR) rt (smem s p) bf (smem s (add p one)) (sregs s zero) (sregs s one) (smem s (add p two)) (pick Nat res zero (sregs s one)) (smem s rw) (smem s pe))'
CA='(checksA rt p rw pe bf m1 mw res)'
mot=f"(fun (res : Bit) => Iff (Pass {CA} s) {PAA})"
def iffid(a,b): return f'(@and_intro ({a} -> {b}) ({b} -> {a}) (fun (h : {a}) => h) (fun (h : {b}) => h))'
cs=[iffid(f"(Pass {CA.replace('res)',c+')')} s)", PAA.replace('res ',c+' ')) for c in ['yes','no']]
PA=f'(PassAtG (natSub maxWord one) maxWord (smem s CUR) (rec t) (smem s (kaslot t b)) (kBefore op) (smem s (add (kaslot t b) one)) (sregs s zero) (sregs s one) (smem s (add (kaslot t b) two)) (pick Nat (kIsRes op) zero (sregs s one)) (smem s (row t)) (smem s (add (kaslot t (notB b)) two)))'
PA0=PA
p='(kaslot t b)'; p1=f'(add {p} one)'; p2=f'(add {p} two)'
o.append(f'''theorem pass_unfoldA (s : MSt) (rt p rw pe bf m1 mw : Nat) : forall (res : Bit), Iff (Pass {CA} s) {PAA} :=
  bitInd {mot}
    {cs[0]}
    {cs[1]}
''')
o.append(f'''theorem check_spec {T} (s : MSt) : Iff (Pass (checks t b op) s) (Allowed t b op s) :=
  @and_intro (Pass (checks t b op) s -> Allowed t b op s) (Allowed t b op s -> Pass (checks t b op) s)
    (fun (h : Pass (checks t b op) s) => @and_left ({PA0} -> Allowed t b op s) (Allowed t b op s -> {PA0}) (pass_allow (smem s CUR) (rec t) (smem s {p}) (kBefore op) (smem s {p1}) (sregs s zero) (sregs s one) (smem s {p2}) (pick Nat (kIsRes op) zero (sregs s one)) (smem s (row t)) (smem s (add (kaslot t (notB b)) two)))
      (@and_left (Pass (checks t b op) s -> {PA0}) ({PA0} -> Pass (checks t b op) s) (pass_unfoldA s (rec t) (kaslot t b) (row t) (add (kaslot t (notB b)) two) (kBefore op) (natSub maxWord one) maxWord (kIsRes op)) h))
    (fun (h : Allowed t b op s) => @and_right (Pass (checks t b op) s -> {PA0}) ({PA0} -> Pass (checks t b op) s) (pass_unfoldA s (rec t) (kaslot t b) (row t) (add (kaslot t (notB b)) two) (kBefore op) (natSub maxWord one) maxWord (kIsRes op))
      (@and_right ({PA0} -> Allowed t b op s) (Allowed t b op s -> {PA0}) (pass_allow (smem s CUR) (rec t) (smem s {p}) (kBefore op) (smem s {p1}) (sregs s zero) (sregs s one) (smem s {p2}) (pick Nat (kIsRes op) zero (sregs s one)) (smem s (row t)) (smem s (add (kaslot t (notB b)) two))) h))
''')
CL=[f'(forall (s : MSt), Eq Heap (smem (srun (chain {L(x)}) s)) (smem s))' for x in blocks]
o.append(f'''theorem clean_checksA (rt p rw pe bf m1 mw : Nat) (res : Bit) : Clean {CA} :=
  {intro(CL,['(fun (s : MSt) => eq_refl (smem s))']*12,'Truth','truth')}
theorem clean_checks {T} : Clean (checks t b op) :=
  clean_checksA (rec t) (kaslot t b) (row t) (add (kaslot t (notB b)) two) (kBefore op) (natSub maxWord one) maxWord (kIsRes op)
''')
U='(srun (writeSlot (kaslot t b) op) (foldS (checks t b op) s))'
WS=lambda u: f'(And (Eq Nat (sregs {u} ka16) one) (Eq Heap (smem {u}) (commit t b op s)))'
CQ=lambda c: f'(upd (upd (upd (smem s) q (kAfter {c})) (add q one) (add (sregs s zero) (pick Nat (kIsFin {c}) one zero))) (add q two) (pick Nat (kIsFin {c}) zero (sregs s one)))'
UA=lambda c: f'(srun (writeSlot q {c}) (foldS {CA} s))'
WSA=lambda c: f'(And (Eq Nat (sregs {UA(c)} ka16) one) (Eq Heap (smem {UA(c)}) {CQ(c)}))'
def wcaseA(c):
    return f'(@and_intro (Eq Nat (sregs {UA(c)} ka16) one) (Eq Heap (smem {UA(c)}) {CQ(c)}) (eq_refl one) (eq_refl {CQ(c)}))'
o.append(f'''theorem write_specA (rt p rw pe bf m1 mw : Nat) (res : Bit) (q : Nat) (s : MSt) : forall (op : KOp), {WSA('op')} :=
  kopInd (fun (op : KOp) => {WSA('op')})
    {wcaseA('kreserve')}
    {wcaseA('kdispatch')}
    {wcaseA('kfinish')}
theorem write_spec (t : Nat) (b : Bit) (s : MSt) (op : KOp) : {WS(U)} :=
  write_specA (rec t) (kaslot t b) (row t) (add (kaslot t (notB b)) two) (kBefore op) (natSub maxWord one) maxWord (kIsRes op) (kaslot t b) s op
''')
AL='(Allowed t b op s)'
R1=lambda u: f'(And {AL} (And (Eq Nat (sregs {u} ka16) one) (Eq Heap (smem {u}) (commit t b op s))))'
R2=lambda u: f'(And (Not {AL}) (And (Eq Nat (sregs {u} ka16) zero) (Eq Heap (smem {u}) (smem s))))'
o.append(f'''def Result : Nat -> Bit -> KOp -> MSt -> MSt -> Prop := fun {T} (s u : MSt) => Or {R1('u')} {R2('u')}
''')
K='(writeSlot (kaslot t b) op)'; X='(checks t b op)'; F=f'(foldS {X} s)'
EXR=f'(Ex MSt (fun (u : MSt) => Ex Cost (fun (c : Cost) => And (Eval (transition t b op) s u c) (Result t b op s u))))'
Q1=f'(Pass {X} s) (Eq MSt u (srun {K} {F}))'
Q2=f'(Not (Pass {X} s)) (And (Eq Nat (sregs u ka16) zero) (Eq Heap (smem u) (smem s)))'
CS=f'(Pass {X} s -> {AL}) ({AL} -> Pass {X} s)'
o.append(f'''# Total, including malformed inputs. No invariant needed for exact rejection.
theorem transition_spec {T} (s : MSt) : {EXR} :=
  guarded {K} (chain_straight {W('(kaslot t b)')}) {X} (clean_checks t b op) s {EXR}
    (fun (u : MSt) (hu : Ex Cost (fun (c : Cost) => And (Eval (transition t b op) s u c) (GRes {X} {K} s u))) =>
      hu {EXR} (fun (c : Cost) (p : And (Eval (transition t b op) s u c) (GRes {X} {K} s u)) =>
        ex_intro (fun (u : MSt) => Ex Cost (fun (c : Cost) => And (Eval (transition t b op) s u c) (Result t b op s u))) u
          (ex_intro (fun (c : Cost) => And (Eval (transition t b op) s u c) (Result t b op s u)) c
            (@and_intro (Eval (transition t b op) s u c) (Result t b op s u) (@and_left (Eval (transition t b op) s u c) (GRes {X} {K} s u) p)
              (@and_right (Eval (transition t b op) s u c) (GRes {X} {K} s u) p (Result t b op s u)
                (fun (q : And {Q1}) => @or_inl {R1('u')} {R2('u')}
                  (@and_intro {AL} (And (Eq Nat (sregs u ka16) one) (Eq Heap (smem u) (commit t b op s)))
                    (@and_left {CS} (check_spec t b op s) (@and_left {Q1} q))
                    (@eq_subst MSt (srun {K} {F}) u (fun (z : MSt) => {WS('z')}) (@eq_symm MSt u (srun {K} {F}) (@and_right {Q1} q)) (write_spec t b s op))))
                (fun (q : And {Q2}) => @or_inr {R1('u')} {R2('u')}
                  (@and_intro (Not {AL}) (And (Eq Nat (sregs u ka16) zero) (Eq Heap (smem u) (smem s)))
                    (fun (a : {AL}) => @and_left {Q2} q (@and_right {CS} (check_spec t b op s) a))
                    (@and_right {Q2} q))))))))
''')
print('\n'.join(o))
