def And(a,b): return f'(And {a} {b})'
def nest(cs, tail=None):
    t = tail
    for c in reversed(cs):
        t = c if t is None else And(c,t)
    return t
def proj(cs, i, h, tail=None):
    # i-th conjunct of nest(cs,tail)
    cur=h
    for j in range(i):
        rest=nest(cs[j+1:],tail)
        cur=f'(@and_right {cs[j]} {rest} {cur})'
    if i==len(cs)-1 and tail is None: return cur
    rest=nest(cs[i+1:],tail)
    return f'(@and_left {cs[i]} {rest} {cur})'
def intro(cs, ps, tail=None, tailp=None):
    if len(cs)==1 and tail is None: return ps[0]
    rest=nest(cs[1:],tail) if len(cs)>1 else tail
    inner=intro(cs[1:],ps[1:],tail,tailp) if len(cs)>1 else tailp
    return f'(@and_intro {cs[0]} {rest} {ps[0]} {inner})'
Z=lambda x: f'(Eq Nat {x} zero)'
S=lambda a,b: f'(natSub {a} {b})'
args='(cm rt pm bf em r0 r1 cg E cap pr : Nat)'
P=[Z(S('cm','rt')),Z(S('rt','cm')),Z(S('pm','bf')),Z(S('bf','pm')),Z(S('em','r0')),Z(S('r0','em')),
   Z(S('r0','m1')),Z(S('one','r1')),Z(S('cg','E')),Z(S('E','cg')),Z(S('cap','mw')),Z(S('r1',S('cap','pr')))]
A=['(Eq Nat cm rt)','(Eq Nat pm bf)','(Eq Nat em r0)','(Lt r0 maxWord)','(Lt zero r1)','(Le cap maxWord)','(Le (add r1 pr) cap)','(Eq Nat cg E)']
PT=nest(P,'Truth'); AT=nest(A)
out=[]
out.append('''
# Saturating-difference tests.
theorem sz_le (a b : Nat) (h : Eq Nat (natSub a b) zero) : Le a b :=
  rw_le a (add (natSub a b) b) a b (eq_refl a)
    (@eq_trans Nat (add (natSub a b) b) (add zero b) b (@eq_congr Nat Nat (natSub a b) zero (fun (z : Nat) => add z b) h) (zero_add b))
    (le_sub_add a b)
theorem le_sz (a b : Nat) (h : Le a b) : Eq Nat (natSub a b) zero := sub_eq_zero b a h
theorem both_eq (a b : Nat) (x : Eq Nat (natSub a b) zero) (y : Eq Nat (natSub b a) zero) : Eq Nat a b :=
  le_antisymm a b (sz_le a b x) (sz_le b a y)
theorem eq_sz (a b : Nat) (e : Eq Nat a b) : Eq Nat (natSub a b) zero :=
  @eq_subst Nat a b (fun (z : Nat) => Eq Nat (natSub a z) zero) e (sub_self a)
theorem eq_sz2 (a b : Nat) (e : Eq Nat a b) : Eq Nat (natSub b a) zero :=
  @eq_subst Nat a b (fun (z : Nat) => Eq Nat (natSub z a) zero) e (sub_self a)
# A positive request fitting the remainder rules out truncated subtraction.
theorem room_fwd (r q c : Nat) (pos : Le one r) (h : Le r (natSub c q)) : Le (add r q) c :=
  le_total q c (Le (add r q) c)
    (fun (hq : Le q c) => rw_le (add r q) (add (natSub c q) q) (add r q) c (eq_refl (add r q)) (sub_add_le q c hq) (add_le_add_r r (natSub c q) h q))
    (fun (hc : Le c q) => not_succ_le_zero zero (Le (add r q) c)
      (le_trans one r zero pos (rw_le r (natSub c q) r zero (eq_refl r) (sub_eq_zero q c hc) h)))
theorem room_bwd (r q c : Nat) (h : Le (add r q) c) : Le r (natSub c q) :=
  add_le_cancel_r r (natSub c q) q
    (rw_le (add r q) c (add r q) (add (natSub c q) q) (eq_refl (add r q))
      (@eq_symm Nat (add (natSub c q) q) c (sub_add_le q c (le_trans q (add r q) c (le_add_l r q) h))) h)
''')
out.append(f'def PassAtG : forall (m1 mw : Nat) {args}, Prop := fun (m1 mw : Nat) {args} =>\n  {PT}')
out.append(f'def AllowAt : forall {args}, Prop := fun {args} =>\n  {AT}')
h='h'
p=lambda i: proj(P,i,h,'Truth')
fwd=intro(A,[f'(both_eq cm rt {p(0)} {p(1)})', f'(both_eq pm bf {p(2)} {p(3)})', f'(both_eq em r0 {p(4)} {p(5)})',
  f'(sz_le r0 (natSub maxWord one) {p(6)})', f'(sz_le one r1 {p(7)})', f'(sz_le cap maxWord {p(10)})',
  f'(room_fwd r1 pr cap (sz_le one r1 {p(7)}) (sz_le r1 (natSub cap pr) {p(11)}))', f'(both_eq cg E {p(8)} {p(9)})'])
a=lambda i: proj(A,i,'h')
bwd=intro(P,[f'(eq_sz cm rt {a(0)})',f'(eq_sz2 cm rt {a(0)})',f'(eq_sz pm bf {a(1)})',f'(eq_sz2 pm bf {a(1)})',
  f'(eq_sz em r0 {a(2)})',f'(eq_sz2 em r0 {a(2)})',f'(le_sz r0 (natSub maxWord one) {a(3)})',f'(le_sz one r1 {a(4)})',
  f'(eq_sz cg E {a(7)})',f'(eq_sz2 cg E {a(7)})',f'(le_sz cap maxWord {a(5)})',f'(le_sz r1 (natSub cap pr) (room_bwd r1 pr cap {a(6)}))'],'Truth','truth')
out.append(f'''theorem pass_allow {args} : Iff (PassAtG (natSub maxWord one) maxWord cm rt pm bf em r0 r1 cg E cap pr) (AllowAt cm rt pm bf em r0 r1 cg E cap pr) :=
  @and_intro (PassAtG (natSub maxWord one) maxWord cm rt pm bf em r0 r1 cg E cap pr -> AllowAt cm rt pm bf em r0 r1 cg E cap pr) (AllowAt cm rt pm bf em r0 r1 cg E cap pr -> PassAtG (natSub maxWord one) maxWord cm rt pm bf em r0 r1 cg E cap pr)
    (fun (h : {PT.replace('m1','(natSub maxWord one)').replace('mw','maxWord')}) => {fwd.replace('m1','(natSub maxWord one)').replace('mw','maxWord')})
    (fun (h : {AT}) => {bwd.replace('m1','(natSub maxWord one)').replace('mw','maxWord')})
''')
if __name__=='__main__': print('\n'.join(out))
