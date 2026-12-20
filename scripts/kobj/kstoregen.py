#!/usr/bin/env python3
"""Generate FormLang/KStore.form (behavioural port of FormLang/Sys/KStore.lean)."""
import sys
def AND(ts): return ts[0] if len(ts)==1 else f"(And {ts[0]} {AND(ts[1:])})"
def mk(ts, ps): return ps[0] if len(ts)==1 else f"(@and_intro {ts[0]} {AND(ts[1:])} {ps[0]} {mk(ts[1:],ps[1:])})"
class B:
    def __init__(s,x): s.x=x
    def __str__(s): return f"(sbasic ({s.x}))"
class Sq:
    def __init__(s,a,b): s.a,s.b=a,b
    def __str__(s): return f"(sseq {s.a} {s.b})"
class If:
    def __init__(s,r,a,b): s.r,s.a,s.b=r,a,b
    def __str__(s): return f"(sifz {s.r} {s.a} {s.b})"
class Asm:
    def __str__(s): return "(sasm inil)"
def chain(xs, tail):
    return tail if not xs else Sq(B(xs[0]), chain(xs[1:], tail))
def seqs(P, xs, tail, u, k):
    """proof of GP P (chain xs tail) u, k(u') proves GP P tail u'."""
    if not xs: return k(u)
    rest = chain(xs[1:], tail)
    u2 = f"(execB ({xs[0]}) {u})"
    return f"(gp_seq_basic {P} ({xs[0]}) {rest} {u}\n  {seqs(P, xs[1:], tail, u2, k)})"
def ifz(P, node, u, hz, kz, hn, knz):
    hzT = f"(Eq Nat (sregs {u} {node.r}) zero)"
    return (f"(zero_or_nz (sregs {u} {node.r}) (GP {P} {node} {u})\n  (fun ({hz} : {hzT}) => gp_ifz_z {P} {node.r} {node.a} {node.b} {u} {hz} {kz})\n"
            f"  (fun ({hn} : Not {hzT}) => gp_ifz_nz {P} {node.r} {node.a} {node.b} {u} {hn} {knz}))")
s0,s1,s2,s3 = "(sregs s zero)","(sregs s one)","(sregs s two)","(sregs s three)"
def access(w):
    wr = chain(["li kc19 one","isub kc17 kc17 kc19"], If("kc17", chain(["st kc18 three"], B("li kc16 one")), Asm()))
    return chain(["li kc18 b","iadd kc18 kc18 one"], If("kc17", chain(["ld two kc18"], B("li kc16 one")), wr if w=="yes" else Asm()))
PRE = ["li kc16 zero","isub kc17 two kc16","li two zero","li kc18 o","isub kc19 zero kc18","isub kc20 kc18 zero","iadd kc19 kc19 kc20"]
def prog(w):
    inner = chain(["li kc18 l","isub kc19 kc18 one"], If("kc19", Asm(), access(w)))
    return chain(PRE, If("kc19", inner, Asm()))
OK, RD, WR = f"(ksOkB o l {s0} {s1})", f"(ksRdB {s2})", lambda w: f"(ksWrB {w} {s2})"
def leaf(w, t, ok, rd, wr, eok, erd, ewr):
    # ksG b s t OK RD WR from concrete bits ok rd wr and equations
    g = f"(@and_intro (Eq Nat (sregs {t} kc16) (pick Nat {ok} (pick Nat {rd} one (pick Nat {wr} one zero)) zero)) (And (Eq Nat (sregs {t} two) (pick Nat {ok} (pick Nat {rd} (smem s (add b {s1})) zero) zero)) (Eq Heap (smem {t}) (pick Heap {ok} (pick Heap {rd} (smem s) (pick Heap {wr} (upd (smem s) (add b {s1}) {s3}) (smem s))) (smem s)))) (eq_refl (sregs {t} kc16)) (@and_intro (Eq Nat (sregs {t} two) (pick Nat {ok} (pick Nat {rd} (smem s (add b {s1})) zero) zero)) (Eq Heap (smem {t}) (pick Heap {ok} (pick Heap {rd} (smem s) (pick Heap {wr} (upd (smem s) (add b {s1}) {s3}) (smem s))) (smem s))) (eq_refl (sregs {t} two)) (eq_refl (smem {t}))))"
    return f"(ks_fix b s {t} {OK} {RD} {WR(w)} {ok} {rd} {wr} {eok} {erd} {ewr} {g})"
def proof(w):
    P = f"(ksSpec b o l {w} s)"
    u7 = "s"
    for x in PRE: u7 = f"(execB ({x}) {u7})"
    top = If("kc19", chain(["li kc18 l","isub kc19 kc18 one"], If("kc19", Asm(), access(w))), Asm())
    def after_pre(u):
        def inner(u9):
            node = If("kc19", Asm(), access(w))
            def acc(u11):
                rdn = If("kc17", chain(["ld two kc18"], B("li kc16 one")), None)
                accnode = access(w).b.b  # the If on kc17
                okyes = f"(ks_ok_yes o l {s0} {s1} (ks_own_z o {s0} hz1) hn2)"
                rdL = seqs(P, ["ld two kc18"], B("li kc16 one"), u11,
                           lambda u12: f"(gp_basic {P} (li kc16 one) {u12} {leaf(w, f'(execB (li kc16 one) {u12})', 'yes', 'yes', WR(w), okyes, f'(gp_beq_yes {s2} zero hz3)', f'(eq_refl {WR(w)})')})")
                rdno = f"(@bn_beq_ne {s2} zero hn3)"
                if w == "no":
                    nz = f"(gp_asm_nil {P} {u11} {leaf(w, u11, 'yes', 'no', 'no', okyes, rdno, f'(@andB_no_right no (beq {s2} one) (eq_refl no))')})"
                else:
                    wrnode = accnode.b
                    def wrk(u15):
                        wif = wrnode.b.b
                        st = seqs(P, ["st kc18 three"], B("li kc16 one"), u15,
                                  lambda u16: f"(gp_basic {P} (li kc16 one) {u16} {leaf(w, f'(execB (li kc16 one) {u16})', 'yes', 'no', 'yes', okyes, rdno, f'(@andB_yes (beq {s2} one) yes (gp_beq_yes {s2} one (ks_one {s2} hn3 hz4)) (eq_refl yes))')})")
                        rej = f"(gp_asm_nil {P} {u15} {leaf(w, u15, 'yes', 'no', 'no', okyes, rdno, f'(@andB_no_left (beq {s2} one) yes (@bn_beq_ne {s2} one (ks_not_one {s2} hn4)))')})"
                        return ifz(P, wif, u15, "hz4", st, "hn4", rej)
                    nz = seqs(P, ["li kc19 one","isub kc17 kc17 kc19"], wrnode.b.b, u11, wrk)
                return ifz(P, accnode, u11, "hz3", rdL, "hn3", nz)
            limrej = f"(gp_asm_nil {P} {u9} {leaf(w, u9, 'no', RD, WR(w), f'(@andB_no_right (leb (succ {s1}) l) (beq {s0} o) (ks_lim_no l {s1} hz2))', f'(eq_refl {RD})', f'(eq_refl {WR(w)})')})"
            return ifz(P, node, u9, "hz2", limrej, "hn2", seqs(P, ["li kc18 b","iadd kc18 kc18 one"], access(w).b.b, u9, acc))
        bad = f"(gp_asm_nil {P} {u} {leaf(w, u, 'no', RD, WR(w), f'(@andB_no_left (beq {s0} o) (leb (succ {s1}) l) (@bn_beq_ne {s0} o (ks_own_ne o {s0} hn1)))', f'(eq_refl {RD})', f'(eq_refl {WR(w)})')})"
        return ifz(P, top, u, "hz1", seqs(P, ["li kc18 l","isub kc19 kc18 one"], top.a.b.b, u, inner), "hn1", bad)
    return seqs(P, PRE, top, "s", after_pre)
o=[]; P=o.append
P("""import KStoreStmt
import KObjGP
import NatMinMax

# Behavioural half of FormLang/Sys/KStore.lean, ported to Form (generated by
# scripts/kobj/kstoregen.py). Lean `spec` (a triple) is ksSpec, the three
# component equations with the same if-structure as decidable bits:
#   terminates -> ks_terminates, contract -> ks_contract, reject -> ks_reject,
#   read_word -> ks_read_word, write_word -> ks_write_word, frame -> ks_frame.
# Proofs are for the generic ksSyscallG b o l w (any base b); Lean's code is
# b = ksBase o (ksSyscall). Also bounded -> ks_bounded (row count n generic),
# disjoint -> ks_disjoint, write_isolation, read_isolation. Instance: ks_valid_ex.
# Typed Cap: ksTen/ksLim normal forms give ks_bounded_cap and
# ks_write_isolation_cap with no bound hypotheses (ks_ten_lt, ks_lim_le).
# NON-PORT: private `execute` is replaced by ks_spec.

def ksOkB : Nat -> Nat -> Nat -> Nat -> Bit := fun (o l s0 s1 : Nat) => andB (beq s0 o) (leb (succ s1) l)
def ksRdB : Nat -> Bit := fun (s2 : Nat) => beq s2 zero
def ksWrB : Bit -> Nat -> Bit := fun (w : Bit) (s2 : Nat) => andB (beq s2 one) w
def ksG : Nat -> MSt -> MSt -> Bit -> Bit -> Bit -> Prop := fun (b : Nat) (s t : MSt) (ok rd wr : Bit) =>
  And (Eq Nat (sregs t kc16) (pick Nat ok (pick Nat rd one (pick Nat wr one zero)) zero))
  (And (Eq Nat (sregs t two) (pick Nat ok (pick Nat rd (smem s (add b (sregs s one))) zero) zero))
       (Eq Heap (smem t) (pick Heap ok (pick Heap rd (smem s) (pick Heap wr (upd (smem s) (add b (sregs s one)) (sregs s three)) (smem s))) (smem s))))
# Lean `spec g s` = (t.regs 16, t.regs 2, t.mem), componentwise.
def ksSpec : Nat -> Nat -> Nat -> Bit -> MSt -> MSt -> Prop := fun (b o l : Nat) (w : Bit) (s t : MSt) =>
  ksG b s t (ksOkB o l (sregs s zero) (sregs s one)) (ksRdB (sregs s two)) (ksWrB w (sregs s two))
def ksValid : Nat -> Nat -> MSt -> Prop := fun (o l : Nat) (s : MSt) => And (Eq Nat (sregs s zero) o) (Lt (sregs s one) l)

theorem ks_fix (b : Nat) (s t : MSt) (ok rd wr ok2 rd2 wr2 : Bit) (e1 : Eq Bit ok ok2) (e2 : Eq Bit rd rd2) (e3 : Eq Bit wr wr2) (h : ksG b s t ok2 rd2 wr2) : ksG b s t ok rd wr :=
  @eq_subst Bit ok2 ok (fun (z : Bit) => ksG b s t z rd wr) (@eq_symm Bit ok ok2 e1)
    (@eq_subst Bit rd2 rd (fun (z : Bit) => ksG b s t ok2 z wr) (@eq_symm Bit rd rd2 e2)
      (@eq_subst Bit wr2 wr (fun (z : Bit) => ksG b s t ok2 rd2 z) (@eq_symm Bit wr wr2 e3) h))

# Owner test: (s0 - o) + (o - s0) = 0 iff s0 = o.
theorem ks_add_z (x : Nat) : forall (y : Nat), Eq Nat (add x y) zero -> Eq Nat y zero :=
  fun (y : Nat) => nat_cases y (fun (z : Nat) => Eq Nat (add x z) zero -> Eq Nat z zero)
    (fun (h : Eq Nat (add x zero) zero) => eq_refl zero)
    (fun (k : Nat) (h : Eq Nat (add x (succ k)) zero) => succ_ne_zero (add x k) (Eq Nat (succ k) zero) h)
theorem ks_own_z (o s0 : Nat) (h : Eq Nat (add (natSub s0 o) (natSub o s0)) zero) : Eq Nat s0 o :=
  le_antisymm s0 o
    (gp_sz_le s0 o (@eq_trans Nat (natSub s0 o) (add (natSub s0 o) (natSub o s0)) zero
      (@eq_subst Nat zero (natSub o s0) (fun (z : Nat) => Eq Nat (natSub s0 o) (add (natSub s0 o) z)) (@eq_symm Nat (natSub o s0) zero (ks_add_z (natSub s0 o) (natSub o s0) h)) (eq_refl (natSub s0 o))) h))
    (gp_sz_le o s0 (ks_add_z (natSub s0 o) (natSub o s0) h))
theorem ks_own_ne (o s0 : Nat) (hn : Not (Eq Nat (add (natSub s0 o) (natSub o s0)) zero)) (e : Eq Nat s0 o) : Falsity :=
  hn (@eq_subst Nat o s0 (fun (z : Nat) => Eq Nat (add (natSub z o) (natSub o z)) zero) (@eq_symm Nat s0 o e)
    (@eq_trans Nat (add (natSub o o) (natSub o o)) (add zero zero) zero
      (@eq_trans Nat (add (natSub o o) (natSub o o)) (add zero (natSub o o)) (add zero zero)
        (@eq_congr Nat Nat (natSub o o) zero (fun (z : Nat) => add z (natSub o o)) (sub_self o))
        (@eq_congr Nat Nat (natSub o o) zero (fun (z : Nat) => add zero z) (sub_self o)))
      (eq_refl zero)))
theorem ks_lim_no (l s1 : Nat) (h : Eq Nat (natSub l s1) zero) : Eq Bit (leb (succ s1) l) no :=
  @bn_leb_false (succ s1) l (gp_sz_le l s1 h)
theorem ks_lt (l s1 : Nat) (hn : Not (Eq Nat (natSub l s1) zero)) : Lt s1 l :=
  lt_or_le s1 l (Lt s1 l) (fun (x : Lt s1 l) => x) (fun (y : Le l s1) => hn (gp_le_sz l s1 y) (Lt s1 l))
theorem ks_ok_yes (o l s0 s1 : Nat) (e : Eq Nat s0 o) (hn : Not (Eq Nat (natSub l s1) zero)) : Eq Bit (ksOkB o l s0 s1) yes :=
  @andB_yes (beq s0 o) (leb (succ s1) l) (gp_beq_yes s0 o e) (ks_lt l s1 hn)
theorem ks_one (s2 : Nat) (hn : Not (Eq Nat s2 zero)) (h : Eq Nat (natSub s2 one) zero) : Eq Nat s2 one :=
  nat_cases s2 (fun (z : Nat) => Not (Eq Nat z zero) -> Eq Nat (natSub z one) zero -> Eq Nat z one)
    (fun (a : Not (Eq Nat zero zero)) (b : Eq Nat (natSub zero one) zero) => a (eq_refl zero) (Eq Nat zero one))
    (fun (k : Nat) (a : Not (Eq Nat (succ k) zero)) (b : Eq Nat (natSub (succ k) one) zero) => @eq_congr Nat Nat k zero succ b) hn h
theorem ks_not_one (s2 : Nat) (hn : Not (Eq Nat (natSub s2 one) zero)) (e : Eq Nat s2 one) : Falsity :=
  hn (@eq_subst Nat one s2 (fun (z : Nat) => Eq Nat (natSub z one) zero) (@eq_symm Nat s2 one e) (eq_refl zero))
""")
for w in ["yes","no"]:
    P(f"theorem ks_spec_{w} (b o l : Nat) (s : MSt) : GP (ksSpec b o l {w} s) (ksSyscallG b o l {w}) s :=\n  {proof(w)}")
P("""theorem ks_spec (b o l : Nat) (w : Bit) (s : MSt) : GP (ksSpec b o l w s) (ksSyscallG b o l w) s :=
  bit_cases w (GP (ksSpec b o l w s) (ksSyscallG b o l w) s)
    (fun (h : Same w yes) => h (fun (z : Bit) => GP (ksSpec b o l z s) (ksSyscallG b o l z) s -> GP (ksSpec b o l w s) (ksSyscallG b o l w) s)
       (fun (x : GP (ksSpec b o l w s) (ksSyscallG b o l w) s) => x) (ks_spec_yes b o l s))
    (fun (h : Same w no) => h (fun (z : Bit) => GP (ksSpec b o l z s) (ksSyscallG b o l z) s -> GP (ksSpec b o l w s) (ksSyscallG b o l w) s)
       (fun (x : GP (ksSpec b o l w s) (ksSyscallG b o l w) s) => x) (ks_spec_no b o l s))
""")
open(sys.argv[1],"w").write("\n".join(o))
RUN = "(Steps (ksCode o l w) (ofNat zero) s (ofNat (ilen (ksCode o l w))) t c)"
IMP = "{o l : Nat} {w : Bit} {s t : MSt} {c : Cost}"
Bb = "(ksBase o)"
REJ = "(And (Eq Nat (sregs t kc16) zero) (And (Eq Nat (sregs t two) zero) (Eq Heap (smem t) (smem s))))"
SP = f"(ksSpec {Bb} o l w s t)"
def bits(t="t"):
    return f"(ksOkB o l (sregs s zero) (sregs s one)) (ksRdB (sregs s two)) (ksWrB w (sregs s two))"
d = []
D = d.append
D(f"""
theorem ks_unfix (b : Nat) (s t : MSt) (ok rd wr ok2 rd2 wr2 : Bit) (e1 : Eq Bit ok ok2) (e2 : Eq Bit rd rd2) (e3 : Eq Bit wr wr2) (h : ksG b s t ok rd wr) : ksG b s t ok2 rd2 wr2 :=
  ks_fix b s t ok2 rd2 wr2 ok rd wr (@eq_symm Bit ok ok2 e1) (@eq_symm Bit rd rd2 e2) (@eq_symm Bit wr wr2 e3) h

# Lean `terminates` and `contract` (code g = ksCode o l w, base = 64 * o).
theorem ks_terminates (o l : Nat) (w : Bit) (s : MSt) :
    Ex MSt (fun (t : MSt) => Ex Cost (fun (c : Cost) => And {RUN} (ksSpec {Bb} o l w s t))) :=
  gp_steps (ksSpec {Bb} o l w s) (ksSyscall o l w) s (ks_spec {Bb} o l w s)
theorem ks_contract {IMP} (run : {RUN}) : {SP} :=
  gp_contract (ksSpec {Bb} o l w s) (ksSyscall o l w) s t c (ks_spec {Bb} o l w s) run

theorem ks_okv (o l : Nat) (s : MSt) (ok : ksValid o l s) : Eq Bit (ksOkB o l (sregs s zero) (sregs s one)) yes :=
  ks_ok_yes o l (sregs s zero) (sregs s one) (@and_left (Eq Nat (sregs s zero) o) (Lt (sregs s one) l) ok)
    (fun (e : Eq Nat (natSub l (sregs s one)) zero) => not_lt_le (sregs s one) l (@and_right (Eq Nat (sregs s zero) o) (Lt (sregs s one) l) ok) (gp_sz_le l (sregs s one) e) Falsity)

# Lean `read_word`.
theorem ks_read_word {IMP} (run : {RUN}) (ok : ksValid o l s) (op : Eq Nat (sregs s two) zero) :
    And (Eq Nat (sregs t kc16) one) (And (Eq Nat (sregs t two) (smem s (add {Bb} (sregs s one)))) (Eq Heap (smem t) (smem s))) :=
  ks_unfix {Bb} s t {bits()} yes yes (ksWrB w (sregs s two)) (ks_okv o l s ok) (gp_beq_yes (sregs s two) zero op) (eq_refl (ksWrB w (sregs s two))) (ks_contract run)

# Lean `write_word`.
theorem ks_write_word {IMP} (run : {RUN}) (ok : ksValid o l s) (op : Eq Nat (sregs s two) one) (rw : Eq Bit w yes) :
    And (Eq Nat (sregs t kc16) one) (And (Eq Nat (sregs t two) zero) (Eq Heap (smem t) (upd (smem s) (add {Bb} (sregs s one)) (sregs s three)))) :=
  ks_unfix {Bb} s t {bits()} yes no yes (ks_okv o l s ok)
    (@eq_subst Nat one (sregs s two) (fun (z : Nat) => Eq Bit (beq z zero) no) (@eq_symm Nat (sregs s two) one op) (eq_refl no))
    (@andB_yes (beq (sregs s two) one) w (gp_beq_yes (sregs s two) one op) rw) (ks_contract run)

# Lean `reject`.
theorem ks_rej_ok (b : Nat) (s t : MSt) (ok rd wr : Bit) (eo : Eq Bit ok no) (h : ksG b s t ok rd wr) : {REJ} :=
  ks_unfix b s t ok rd wr no rd wr eo (eq_refl rd) (eq_refl wr) h
theorem ks_rej_rw (b : Nat) (s t : MSt) (ok rd wr : Bit) (er : Eq Bit rd no) (ew : Eq Bit wr no) (h : ksG b s t ok rd wr) : {REJ} :=
  bn_bit_cases ok {REJ}
    (fun (ey : Eq Bit ok yes) => ks_unfix b s t ok rd wr yes no no ey er ew h)
    (fun (en : Eq Bit ok no) => ks_rej_ok b s t ok rd wr en h)
theorem ks_reject {IMP} (run : {RUN})
    (bad : Or (Not (Eq Nat (sregs s zero) o)) (Or (Le l (sregs s one)) (Or (Lt one (sregs s two)) (And (Eq Nat (sregs s two) one) (Eq Bit w no))))) : {REJ} :=
  bad {REJ}
    (fun (x : Not (Eq Nat (sregs s zero) o)) => ks_rej_ok {Bb} s t {bits()}
       (@andB_no_left (beq (sregs s zero) o) (leb (succ (sregs s one)) l) (@bn_beq_ne (sregs s zero) o x)) (ks_contract run))
    (fun (y : Or (Le l (sregs s one)) (Or (Lt one (sregs s two)) (And (Eq Nat (sregs s two) one) (Eq Bit w no)))) => y {REJ}
      (fun (y1 : Le l (sregs s one)) => ks_rej_ok {Bb} s t {bits()}
         (@andB_no_right (leb (succ (sregs s one)) l) (beq (sregs s zero) o) (@bn_leb_false (succ (sregs s one)) l y1)) (ks_contract run))
      (fun (y2 : Or (Lt one (sregs s two)) (And (Eq Nat (sregs s two) one) (Eq Bit w no))) => y2 {REJ}
        (fun (z1 : Lt one (sregs s two)) => ks_rej_rw {Bb} s t {bits()}
           (@bn_beq_ne (sregs s two) zero (fun (e : Eq Nat (sregs s two) zero) => holds_no (@eq_subst Nat (sregs s two) zero (fun (q : Nat) => Lt one q) e z1)))
           (@andB_no_left (beq (sregs s two) one) w (@bn_beq_ne (sregs s two) one (fun (e : Eq Nat (sregs s two) one) => lt_irrefl one Falsity (@eq_subst Nat (sregs s two) one (fun (q : Nat) => Lt one q) e z1))))
           (ks_contract run))
        (fun (z2 : And (Eq Nat (sregs s two) one) (Eq Bit w no)) => ks_rej_rw {Bb} s t {bits()}
           (@eq_subst Nat one (sregs s two) (fun (q : Nat) => Eq Bit (beq q zero) no) (@eq_symm Nat (sregs s two) one (@and_left (Eq Nat (sregs s two) one) (Eq Bit w no) z2)) (eq_refl no))
           (@andB_no_right w (beq (sregs s two) one) (@and_right (Eq Nat (sregs s two) one) (Eq Bit w no) z2))
           (ks_contract run))))

# Lean `Granted` and `frame`.
def ksGranted : Nat -> Nat -> Nat -> Prop := fun (b l j : Nat) => And (Le b j) (Lt j (add b l))
theorem ks_pick3 (M U : Heap) (j : Nat) (x y z : Bit) (h : Eq Bit x yes -> Eq Bit z yes -> Eq Nat (U j) (M j)) :
    Eq Nat (pick Heap x (pick Heap y M (pick Heap z U M)) M j) (M j) :=
  bn_bit_cases x (Eq Nat (pick Heap x (pick Heap y M (pick Heap z U M)) M j) (M j))
    (fun (ex : Eq Bit x yes) => @eq_subst Bit yes x (fun (q : Bit) => Eq Nat (pick Heap q (pick Heap y M (pick Heap z U M)) M j) (M j)) (@eq_symm Bit x yes ex)
      (bn_bit_cases y (Eq Nat (pick Heap y M (pick Heap z U M) j) (M j))
        (fun (ey : Eq Bit y yes) => @eq_subst Bit yes y (fun (q : Bit) => Eq Nat (pick Heap q M (pick Heap z U M) j) (M j)) (@eq_symm Bit y yes ey) (eq_refl (M j)))
        (fun (ey : Eq Bit y no) => @eq_subst Bit no y (fun (q : Bit) => Eq Nat (pick Heap q M (pick Heap z U M) j) (M j)) (@eq_symm Bit y no ey)
          (bn_bit_cases z (Eq Nat (pick Heap z U M j) (M j))
            (fun (ez : Eq Bit z yes) => @eq_subst Bit yes z (fun (q : Bit) => Eq Nat (pick Heap q U M j) (M j)) (@eq_symm Bit z yes ez) (h ex ez))
            (fun (ez : Eq Bit z no) => @eq_subst Bit no z (fun (q : Bit) => Eq Nat (pick Heap q U M j) (M j)) (@eq_symm Bit z no ez) (eq_refl (M j)))))))
    (fun (ex : Eq Bit x no) => @eq_subst Bit no x (fun (q : Bit) => Eq Nat (pick Heap q (pick Heap y M (pick Heap z U M)) M j) (M j)) (@eq_symm Bit x no ex) (eq_refl (M j)))
theorem ks_inside (b l s1 : Nat) (lt : Lt s1 l) : ksGranted b l (add b s1) :=
  @and_intro (Le b (add b s1)) (Lt (add b s1) (add b l)) (le_add_r b s1) (add_le_add_l (succ s1) l b lt)
theorem ks_frame {IMP} (run : {RUN}) (j : Nat) (out : Not (ksGranted {Bb} l j)) : Eq Nat (smem t j) (smem s j) :=
  @eq_trans Nat (smem t j) (pick Heap (ksOkB o l (sregs s zero) (sregs s one)) (pick Heap (ksRdB (sregs s two)) (smem s) (pick Heap (ksWrB w (sregs s two)) (upd (smem s) (add {Bb} (sregs s one)) (sregs s three)) (smem s))) (smem s) j) (smem s j)
    (@eq_congr Heap Nat (smem t) (pick Heap (ksOkB o l (sregs s zero) (sregs s one)) (pick Heap (ksRdB (sregs s two)) (smem s) (pick Heap (ksWrB w (sregs s two)) (upd (smem s) (add {Bb} (sregs s one)) (sregs s three)) (smem s))) (smem s)) (fun (m : Heap) => m j)
      (@and_right (Eq Nat (sregs t two) (pick Nat (ksOkB o l (sregs s zero) (sregs s one)) (pick Nat (ksRdB (sregs s two)) (smem s (add {Bb} (sregs s one))) zero) zero)) (Eq Heap (smem t) (pick Heap (ksOkB o l (sregs s zero) (sregs s one)) (pick Heap (ksRdB (sregs s two)) (smem s) (pick Heap (ksWrB w (sregs s two)) (upd (smem s) (add {Bb} (sregs s one)) (sregs s three)) (smem s))) (smem s)))
        (@and_right (Eq Nat (sregs t kc16) (pick Nat (ksOkB o l (sregs s zero) (sregs s one)) (pick Nat (ksRdB (sregs s two)) one (pick Nat (ksWrB w (sregs s two)) one zero)) zero)) (And (Eq Nat (sregs t two) (pick Nat (ksOkB o l (sregs s zero) (sregs s one)) (pick Nat (ksRdB (sregs s two)) (smem s (add {Bb} (sregs s one))) zero) zero)) (Eq Heap (smem t) (pick Heap (ksOkB o l (sregs s zero) (sregs s one)) (pick Heap (ksRdB (sregs s two)) (smem s) (pick Heap (ksWrB w (sregs s two)) (upd (smem s) (add {Bb} (sregs s one)) (sregs s three)) (smem s))) (smem s))))
          (ks_contract run))))
    (ks_pick3 (smem s) (upd (smem s) (add {Bb} (sregs s one)) (sregs s three)) j (ksOkB o l (sregs s zero) (sregs s one)) (ksRdB (sregs s two)) (ksWrB w (sregs s two))
      (fun (ex : Eq Bit (ksOkB o l (sregs s zero) (sregs s one)) yes) (ez : Eq Bit (ksWrB w (sregs s two)) yes) =>
        bn_upd_miss (smem s) (add {Bb} (sregs s one)) (sregs s three) j
          (fun (e : Eq Nat (add {Bb} (sregs s one)) j) => out (@eq_subst Nat (add {Bb} (sregs s one)) j (fun (q : Nat) => ksGranted {Bb} l q) e
            (ks_inside {Bb} l (sregs s one) (land_r (beq (sregs s zero) o) (leb (succ (sregs s one)) l) ex))))))

# Concrete instance: owner 1 (base 64), limit 4, write 8 at offset 2.
theorem ks_valid_ex : ksValid one four (mst (upd (upd (upd (upd (fun (r : Nat) => zero) zero one) one two) two one) three eight) (fun (a : Nat) => zero)) :=
  @and_intro (Eq Nat one one) (Lt two four) (eq_refl one) decide
""")
D(r"""
# Lean `Own`, `bounded`, `disjoint`. Tenants are Nat with the Fin bound as a
# hypothesis; bounded is generic in the arena row count n (Lean: n = 256).
def ksOwn : Nat -> Nat -> Prop := fun (j w : Nat) => And (Le (ksBase j) w) (Lt w (add (ksBase j) ks64))
theorem ks_mul_up (a : Nat) : forall (d : Nat), Le (mul ks64 a) (mul ks64 (add a d)) :=
  natInd (fun (d : Nat) => Le (mul ks64 a) (mul ks64 (add a d))) (le_refl (mul ks64 a))
    (fun (d : Nat) (ih : Le (mul ks64 a) (mul ks64 (add a d))) => le_trans (mul ks64 a) (mul ks64 (add a d)) (add (mul ks64 (add a d)) ks64) ih (le_add_r (mul ks64 (add a d)) ks64))
theorem ks_mul_mono (a b : Nat) (h : Le a b) : Le (mul ks64 a) (mul ks64 b) :=
  @eq_subst Nat (add a (natSub b a)) b (fun (z : Nat) => Le (mul ks64 a) (mul ks64 z))
    (@eq_trans Nat (add a (natSub b a)) (add (natSub b a) a) b (add_comm a (natSub b a)) (sub_add_le a b h)) (ks_mul_up a (natSub b a))
theorem ks_own_lt (j w k : Nat) (h : ksOwn j w) (lt : Lt j k) : Lt w (ksBase k) :=
  le_trans (succ w) (mul ks64 (succ j)) (mul ks64 k) (@and_right (Le (ksBase j) w) (Lt w (add (ksBase j) ks64)) h) (ks_mul_mono (succ j) k lt)
theorem ks_disjoint (j k w : Nat) (ne : Not (Eq Nat j k)) (a : ksOwn j w) : Not (ksOwn k w) :=
  fun (b : ksOwn k w) => lt_or_le j k Falsity
    (fun (l : Lt j k) => lt_irrefl w Falsity (le_trans (succ w) (ksBase k) w (ks_own_lt j w k a l) (@and_left (Le (ksBase k) w) (Lt w (add (ksBase k) ks64)) b)))
    (fun (l : Le k j) => lt_or_le k j Falsity
      (fun (l2 : Lt k j) => lt_irrefl w Falsity (le_trans (succ w) (ksBase j) w (ks_own_lt k w j b l2) (@and_left (Le (ksBase j) w) (Lt w (add (ksBase j) ks64)) a)))
      (fun (l2 : Le j k) => ne (le_antisymm j k l2 l)))
theorem ks_granted_own (o l w : Nat) (hl : Le l ks64) (g : ksGranted (ksBase o) l w) : ksOwn o w :=
  @and_intro (Le (ksBase o) w) (Lt w (add (ksBase o) ks64)) (@and_left (Le (ksBase o) w) (Lt w (add (ksBase o) l)) g)
    (le_trans (succ w) (add (ksBase o) l) (add (ksBase o) ks64) (@and_right (Le (ksBase o) w) (Lt w (add (ksBase o) l)) g) (add_le_add_l l ks64 (ksBase o) hl))
theorem ks_bounded (o l w n : Nat) (hl : Le l ks64) (ho : Lt o n) (g : ksGranted (ksBase o) l w) : And (ksOwn o w) (Lt w (mul ks64 n)) :=
  @and_intro (ksOwn o w) (Lt w (mul ks64 n)) (ks_granted_own o l w hl g)
    (ks_own_lt o w n (ks_granted_own o l w hl g) ho)
# Lean `write_isolation`: a peer tenant's word is never changed.
theorem ks_write_isolation {o l : Nat} {w : Bit} {s t : MSt} {c : Cost} (run : (Steps (ksCode o l w) (ofNat zero) s (ofNat (ilen (ksCode o l w))) t c)) (hl : Le l ks64) (k j : Nat) (other : Not (Eq Nat k o)) (peer : ksOwn k j) : Eq Nat (smem t j) (smem s j) :=
  ks_frame run j (fun (g : ksGranted (ksBase o) l j) => ks_disjoint o k j (fun (e : Eq Nat o k) => other (@eq_symm Nat o k e)) (ks_granted_own o l j hl g) peer)
# Lean `read_isolation`: memory outside the grant cannot affect either reply word.
def ksR16 : Nat -> Nat -> Bit -> Nat -> Nat -> Nat -> Nat := fun (o l : Nat) (w : Bit) (r0 r1 r2 : Nat) => pick Nat (ksOkB o l r0 r1) (pick Nat (ksRdB r2) one (pick Nat (ksWrB w r2) one zero)) zero
def ksR2 : Nat -> Nat -> Nat -> Heap -> Nat -> Nat -> Nat -> Nat := fun (b o l : Nat) (m : Heap) (r0 r1 r2 : Nat) => pick Nat (ksOkB o l r0 r1) (pick Nat (ksRdB r2) (m (add b r1)) zero) zero
theorem ks_args3 (f : Nat -> Nat -> Nat -> Nat) (x0 x1 x2 y0 y1 y2 : Nat) (e0 : Eq Nat x0 y0) (e1 : Eq Nat x1 y1) (e2 : Eq Nat x2 y2) : Eq Nat (f x0 x1 x2) (f y0 y1 y2) :=
  @eq_subst Nat x0 y0 (fun (z : Nat) => Eq Nat (f x0 x1 x2) (f z y1 y2)) e0
    (@eq_subst Nat x1 y1 (fun (z : Nat) => Eq Nat (f x0 x1 x2) (f x0 z y2)) e1
      (@eq_subst Nat x2 y2 (fun (z : Nat) => Eq Nat (f x0 x1 x2) (f x0 x1 z)) e2 (eq_refl (f x0 x1 x2))))
theorem ks_r2_local (b o l : Nat) (m m2 : Heap) (r0 r1 r2 : Nat) (h : Eq Bit (ksOkB o l r0 r1) yes -> Eq Nat (m (add b r1)) (m2 (add b r1))) : Eq Nat (ksR2 b o l m r0 r1 r2) (ksR2 b o l m2 r0 r1 r2) :=
  bn_bit_cases (ksOkB o l r0 r1) (Eq Nat (ksR2 b o l m r0 r1 r2) (ksR2 b o l m2 r0 r1 r2))
    (fun (e : Eq Bit (ksOkB o l r0 r1) yes) => @eq_subst Bit yes (ksOkB o l r0 r1) (fun (z : Bit) => Eq Nat (pick Nat z (pick Nat (ksRdB r2) (m (add b r1)) zero) zero) (pick Nat z (pick Nat (ksRdB r2) (m2 (add b r1)) zero) zero)) (@eq_symm Bit (ksOkB o l r0 r1) yes e)
      (@eq_congr Nat Nat (m (add b r1)) (m2 (add b r1)) (fun (x : Nat) => pick Nat (ksRdB r2) x zero) (h e)))
    (fun (e : Eq Bit (ksOkB o l r0 r1) no) => @eq_subst Bit no (ksOkB o l r0 r1) (fun (z : Bit) => Eq Nat (pick Nat z (pick Nat (ksRdB r2) (m (add b r1)) zero) zero) (pick Nat z (pick Nat (ksRdB r2) (m2 (add b r1)) zero) zero)) (@eq_symm Bit (ksOkB o l r0 r1) no e) (eq_refl zero))
theorem ks_read_isolation {o l : Nat} {w : Bit} {s t s2 t2 : MSt} {c c2 : Cost} (run : (Steps (ksCode o l w) (ofNat zero) s (ofNat (ilen (ksCode o l w))) t c)) (run2 : (Steps (ksCode o l w) (ofNat zero) s2 (ofNat (ilen (ksCode o l w))) t2 c2))
    (args : forall (i : Nat), Lt i four -> Eq Nat (sregs s i) (sregs s2 i)) (localEq : forall (j : Nat), ksGranted (ksBase o) l j -> Eq Nat (smem s j) (smem s2 j)) :
    And (Eq Nat (sregs t kc16) (sregs t2 kc16)) (Eq Nat (sregs t two) (sregs t2 two)) :=
  @and_intro (Eq Nat (sregs t kc16) (sregs t2 kc16)) (Eq Nat (sregs t two) (sregs t2 two))
    (@eq_trans Nat (sregs t kc16) (ksR16 o l w (sregs s zero) (sregs s one) (sregs s two)) (sregs t2 kc16)
      (@and_left (Eq Nat (sregs t kc16) (ksR16 o l w (sregs s zero) (sregs s one) (sregs s two))) (And (Eq Nat (sregs t two) (ksR2 (ksBase o) o l (smem s) (sregs s zero) (sregs s one) (sregs s two))) (Eq Heap (smem t) (pick Heap (ksOkB o l (sregs s zero) (sregs s one)) (pick Heap (ksRdB (sregs s two)) (smem s) (pick Heap (ksWrB w (sregs s two)) (upd (smem s) (add (ksBase o) (sregs s one)) (sregs s three)) (smem s))) (smem s)))) (ks_contract run))
      (@eq_trans Nat (ksR16 o l w (sregs s zero) (sregs s one) (sregs s two)) (ksR16 o l w (sregs s2 zero) (sregs s2 one) (sregs s2 two)) (sregs t2 kc16)
        (ks_args3 (ksR16 o l w) (sregs s zero) (sregs s one) (sregs s two) (sregs s2 zero) (sregs s2 one) (sregs s2 two) (args zero decide) (args one decide) (args two decide))
        (@eq_symm Nat (sregs t2 kc16) (ksR16 o l w (sregs s2 zero) (sregs s2 one) (sregs s2 two))
          (@and_left (Eq Nat (sregs t2 kc16) (ksR16 o l w (sregs s2 zero) (sregs s2 one) (sregs s2 two))) (And (Eq Nat (sregs t2 two) (ksR2 (ksBase o) o l (smem s2) (sregs s2 zero) (sregs s2 one) (sregs s2 two))) (Eq Heap (smem t2) (pick Heap (ksOkB o l (sregs s2 zero) (sregs s2 one)) (pick Heap (ksRdB (sregs s2 two)) (smem s2) (pick Heap (ksWrB w (sregs s2 two)) (upd (smem s2) (add (ksBase o) (sregs s2 one)) (sregs s2 three)) (smem s2))) (smem s2)))) (ks_contract run2)))))
    (@eq_trans Nat (sregs t two) (ksR2 (ksBase o) o l (smem s) (sregs s zero) (sregs s one) (sregs s two)) (sregs t2 two)
      (@and_left (Eq Nat (sregs t two) (ksR2 (ksBase o) o l (smem s) (sregs s zero) (sregs s one) (sregs s two))) (Eq Heap (smem t) (pick Heap (ksOkB o l (sregs s zero) (sregs s one)) (pick Heap (ksRdB (sregs s two)) (smem s) (pick Heap (ksWrB w (sregs s two)) (upd (smem s) (add (ksBase o) (sregs s one)) (sregs s three)) (smem s))) (smem s)))
        (@and_right (Eq Nat (sregs t kc16) (ksR16 o l w (sregs s zero) (sregs s one) (sregs s two))) (And (Eq Nat (sregs t two) (ksR2 (ksBase o) o l (smem s) (sregs s zero) (sregs s one) (sregs s two))) (Eq Heap (smem t) (pick Heap (ksOkB o l (sregs s zero) (sregs s one)) (pick Heap (ksRdB (sregs s two)) (smem s) (pick Heap (ksWrB w (sregs s two)) (upd (smem s) (add (ksBase o) (sregs s one)) (sregs s three)) (smem s))) (smem s)))) (ks_contract run)))
      (@eq_trans Nat (ksR2 (ksBase o) o l (smem s) (sregs s zero) (sregs s one) (sregs s two)) (ksR2 (ksBase o) o l (smem s2) (sregs s zero) (sregs s one) (sregs s two)) (sregs t2 two)
        (ks_r2_local (ksBase o) o l (smem s) (smem s2) (sregs s zero) (sregs s one) (sregs s two)
          (fun (e : Eq Bit (ksOkB o l (sregs s zero) (sregs s one)) yes) => localEq (add (ksBase o) (sregs s one)) (ks_inside (ksBase o) l (sregs s one) (land_r (beq (sregs s zero) o) (leb (succ (sregs s one)) l) e))))
        (@eq_trans Nat (ksR2 (ksBase o) o l (smem s2) (sregs s zero) (sregs s one) (sregs s two)) (ksR2 (ksBase o) o l (smem s2) (sregs s2 zero) (sregs s2 one) (sregs s2 two)) (sregs t2 two)
          (ks_args3 (ksR2 (ksBase o) o l (smem s2)) (sregs s zero) (sregs s one) (sregs s two) (sregs s2 zero) (sregs s2 one) (sregs s2 two) (args zero decide) (args one decide) (args two decide))
          (@eq_symm Nat (sregs t2 two) (ksR2 (ksBase o) o l (smem s2) (sregs s2 zero) (sregs s2 one) (sregs s2 two))
            (@and_left (Eq Nat (sregs t2 two) (ksR2 (ksBase o) o l (smem s2) (sregs s2 zero) (sregs s2 one) (sregs s2 two))) (Eq Heap (smem t2) (pick Heap (ksOkB o l (sregs s2 zero) (sregs s2 one)) (pick Heap (ksRdB (sregs s2 two)) (smem s2) (pick Heap (ksWrB w (sregs s2 two)) (upd (smem s2) (add (ksBase o) (sregs s2 one)) (sregs s2 three)) (smem s2))) (smem s2)))
              (@and_right (Eq Nat (sregs t2 kc16) (ksR16 o l w (sregs s2 zero) (sregs s2 one) (sregs s2 two))) (And (Eq Nat (sregs t2 two) (ksR2 (ksBase o) o l (smem s2) (sregs s2 zero) (sregs s2 one) (sregs s2 two))) (Eq Heap (smem t2) (pick Heap (ksOkB o l (sregs s2 zero) (sregs s2 one)) (pick Heap (ksRdB (sregs s2 two)) (smem s2) (pick Heap (ksWrB w (sregs s2 two)) (upd (smem s2) (add (ksBase o) (sregs s2 one)) (sregs s2 three)) (smem s2))) (smem s2)))) (ks_contract run2)))))))

# Typed caps (Lean Cap: owner : Fin 256, limit : Fin 65). A Fin value is a
# Nat in normal form: ksTen o = min o 255 and ksLim l = min l 64. Every Fin
# value is its own normal form (ks_ten_fix, ks_lim_fix), so quantifying over
# normal forms is quantifying over Lean caps, and the bounds are theorems.
def ksTenN : Nat := mul (mul four four) (mul four four)
def ksTen : Nat -> Nat := fun (o : Nat) => nmin o (pred ksTenN)
def ksLim : Nat -> Nat := fun (l : Nat) => nmin l ks64
theorem ks_ten_lt (o : Nat) : Lt (ksTen o) ksTenN := nmin_le_r o (pred ksTenN)
theorem ks_lim_le (l : Nat) : Le (ksLim l) ks64 := nmin_le_r l ks64
theorem ks_ten_fix (o : Nat) (h : Lt o ksTenN) : Eq Nat (ksTen o) o := nmin_eq_l o (pred ksTenN) h
theorem ks_lim_fix (l : Nat) (h : Le l ks64) : Eq Nat (ksLim l) l := nmin_eq_l l ks64 h
# Lean `bounded` with no side conditions, n = 256.
theorem ks_bounded_cap (o l w : Nat) (g : ksGranted (ksBase (ksTen o)) (ksLim l) w) : And (ksOwn (ksTen o) w) (Lt w (mul ks64 ksTenN)) :=
  ks_bounded (ksTen o) (ksLim l) w ksTenN (ks_lim_le l) (ks_ten_lt o) g
# Lean `write_isolation` for a typed cap.
theorem ks_write_isolation_cap {o l : Nat} {w : Bit} {s t : MSt} {c : Cost} (run : (Steps (ksCode (ksTen o) (ksLim l) w) (ofNat zero) s (ofNat (ilen (ksCode (ksTen o) (ksLim l) w))) t c)) (k j : Nat) (other : Not (Eq Nat k (ksTen o))) (peer : ksOwn k j) : Eq Nat (smem t j) (smem s j) :=
  @ks_write_isolation (ksTen o) (ksLim l) w s t c run (ks_lim_le l) k j other peer
theorem ks_cap_ex : And (Eq Nat (ksTen one) one) (Eq Nat (ksLim four) four) := @and_intro (Eq Nat (ksTen one) one) (Eq Nat (ksLim four) four) (eq_refl one) (eq_refl four)
""")
open(sys.argv[1],"a").write("\n".join(d))
