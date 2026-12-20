def chain(steps):
    """steps: list of (lhs, proof) ending with final rhs: [(a,p_ab),(b,p_bc),(c,None)]"""
    acc_l, acc_p = steps[0][0], steps[0][1]
    cur = steps[1][0]
    for i in range(1, len(steps)-1):
        nxt = steps[i+1][0]
        acc_p = f'(@eq_trans Nat {acc_l} {cur} {nxt} {acc_p} {steps[i][1]})'
        cur = nxt
    return acc_p
def sym(a, b, p): return f'(@eq_symm Nat {a} {b} {p})'
J = lambda i: f'(entry b (add (kroot t) six) {i})'
emit('''def layout : KB -> Tenant -> Bit := fun (b : KB) (t : Tenant) =>
  andB (andB (andB (beq (entry b (add (kroot t) six) three) (dataPA t)) (beq (entry b (add (kroot t) six) four) (dataVA t)))
    (beq (entry b (add (kroot t) six) (val kb2029)) (dataVA t))) (beq (entry b (add (kroot t) six) (val kb2046)) (val kb205000))
def cursor : Tenant -> Nat := fun (t : Tenant) => natDiv (add (dataVA t) u24) u8
def base : Tenant -> Nat := fun (t : Tenant) => add (natDiv (val KBASE) u8) (cursor t)
def sp : Nat := add (val KBASE) (natSub (val kb205000) u8)
''')
a3=f"(beq {J('three')} (dataPA t))"; a4=f"(beq {J('four')} (dataVA t))"; a29=f"(beq {J('(val kb2029)')} (dataVA t))"; a46=f"(beq {J('(val kb2046)')} (val kb205000))"
x34=f"(andB {a3} {a4})"; x29=f"(andB {x34} {a29})"
h1=f"(kand_l {a46} {x29} h)"; h29=f"(kand_r {a29} {x34} {h1})"; h46=f"(kand_r {a46} {x29} h)"
h34=f"(kand_l {a29} {x34} {h1})"; h3=f"(kand_l {a4} {a3} {h34})"; h4=f"(kand_r {a4} {a3} {h34})"
P3=f"(Eq Nat {J('three')} (dataPA t))"; P4=f"(Eq Nat {J('four')} (dataVA t))"
P29=f"(Eq Nat (add (natDiv (val KBASE) u8) (natDiv (add {J('(val kb2029)')} u24) u8)) (base t))"
P46=f"(Eq Nat (add (val KBASE) (natSub {J('(val kb2046)')} u8)) sp)"
emit(f'''theorem saved (b : KB) (t : Tenant) (h : Holds (layout b t)) : And {P3} (And {P4} (And {P29} {P46})) :=
  @and_intro {P3} (And {P4} (And {P29} {P46})) (beq_sound {J('three')} (dataPA t) {h3})
   (@and_intro {P4} (And {P29} {P46}) (beq_sound {J('four')} (dataVA t) {h4})
    (@and_intro {P29} {P46}
      (@eq_congr Nat Nat {J('(val kb2029)')} (dataVA t) (fun (z : Nat) => add (natDiv (val KBASE) u8) (natDiv (add z u24) u8)) (beq_sound {J('(val kb2029)')} (dataVA t) {h29}))
      (@eq_congr Nat Nat {J('(val kb2046)')} (val kb205000) (fun (z : Nat) => add (val KBASE) (natSub z u8)) (beq_sound {J('(val kb2046)')} (val kb205000) {h46}))))
''')
W64=P2('u64',64)
S1=f"(Le (add (val KBASE) (val kb48)) sp)"; S2="(Lt sp (pow2 u64))"; S3="(Eq Nat (natMod sp u16) u8)"
emit(f'''theorem stack : And {S1} (And {S2} {S3}) :=
  @and_intro {S1} (And {S2} {S3}) {fle(Add(KB,Lit('kb48',48)),SP)}
    (@and_intro {S2} {S3} {flt(SP,W64)} {feq(Mod(SP,'four',4,'u16'),8)})
''')
lo=Sub(Sub(SP,N48),KB); hi=Sub(Add(SP,U8),KB)
emit(f'''theorem pl_iff2 (a a2 c c2 v : Nat) (e1 : Eq Nat a a2) (e2 : Eq Nat c c2) : Iff (And (Le a v) (Lt v c)) (And (Le a2 v) (Lt v c2)) :=
  @eq_subst Nat c c2 (fun (z : Nat) => Iff (And (Le a v) (Lt v c)) (And (Le a2 v) (Lt v z))) e2
    (@eq_subst Nat a a2 (fun (z : Nat) => Iff (And (Le a v) (Lt v c)) (And (Le z v) (Lt v c))) e1
      (@and_intro (And (Le a v) (Lt v c) -> And (Le a v) (Lt v c)) (And (Le a v) (Lt v c) -> And (Le a v) (Lt v c)) (fun (x : And (Le a v) (Lt v c)) => x) (fun (x : And (Le a v) (Lt v c)) => x)))
theorem pl_flo : Eq Nat (natSub (natSub sp n48) (val KBASE)) (val kb204fc8) := {feq(lo,0x204fc8)}
theorem pl_fhi : Eq Nat (natSub (add sp u8) (val KBASE)) (val kb205000) := {feq(hi,0x205000)}
theorem frame_bytes (v : Nat) : Iff (wframe sp v) (And (Le (val kb204fc8) v) (Lt v (val kb205000))) :=
  pl_iff2 (natSub (natSub sp n48) (val KBASE)) (val kb204fc8) (natSub (add sp u8) (val KBASE)) (val kb205000) v pl_flo pl_fhi
''')
def b8(t):
    l=Mul(base(t),U8); r=Add(KB,Add(dataVA(t),U24)); assert l.v==r.v
    c=f"(mul u8 (base {t}))"
    return f"(@eq_trans Nat {c} {l.nat} {r.nat} (kd_mul_comm (base {t}) u8) (@eq_trans Nat {l.nat} (val {lit(l.v)}) {r.nat} {feq(l,l.v)} {sym(r.nat,'(val '+lit(r.v)+')',feq(r,r.v))}))"
M8="(fun (t : Tenant) => Eq Nat (mul u8 (base t)) (add (val KBASE) (add (dataVA t) u24)))"
emit(f'''theorem pl_b8 : forall (t : Tenant), Eq Nat (mul u8 (base t)) (add (val KBASE) (add (dataVA t) u24)) :=
  tenantInd {M8} {b8('ta')} {b8('tb')}
''')
B="(base t)"; X="(add (dataVA t) u24)"
emit(f'''theorem scaled (t : Tenant) (j : Nat) : Eq Nat (add zero (mul u8 (add {B} j))) (add (val KBASE) (add {X} (mul u8 j))) :=
  {chain([(f'(add zero (mul u8 (add {B} j)))', f'(zero_add (mul u8 (add {B} j)))'),
          (f'(mul u8 (add {B} j))', f'(mul_add_r u8 {B} j)'),
          (f'(add (mul u8 {B}) (mul u8 j))', f'(@eq_congr Nat Nat (mul u8 {B}) (add (val KBASE) {X}) (fun (z : Nat) => add z (mul u8 j)) (pl_b8 t))'),
          (f'(add (add (val KBASE) {X}) (mul u8 j))', f'(add_assoc (val KBASE) {X} (mul u8 j))'),
          (f'(add (val KBASE) (add {X} (mul u8 j)))', None)])}
''')
exec(open(__file__.replace('.py','-3.py')).read())
exec(open(__file__.replace('.py','-4.py')).read())
exec(open(__file__.replace('.py','-5.py')).read())
exec(open(__file__.replace('.py','-6.py')).read())
exec(open(__file__.replace('.py','-7.py')).read())
exec(open(__file__.replace('.py','-8.py')).read())
