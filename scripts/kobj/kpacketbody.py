G = "(g : Basic -> MSt -> Prop)"
def GGT(P, S, u, g="g"): return f"(Ex MSt (fun (t9 : MSt) => Ex Cost (fun (c9 : Cost) => And (GEval {g} {S} {u} t9 c9) ({P} t9))))"
P(f"""
# ---- Guarded total-correctness wrapper: some guarded run reaches P.
def GG : (Basic -> MSt -> Prop) -> (MSt -> Prop) -> Stmt -> MSt -> Prop := fun {G} (Q : MSt -> Prop) (S : Stmt) (u : MSt) =>
  Ex MSt (fun (t : MSt) => Ex Cost (fun (c : Cost) => And (GEval g S u t c) (Q t)))
theorem gg_intro {G} (Q : MSt -> Prop) (S : Stmt) (u t : MSt) (c : Cost) (e : GEval g S u t c) (q : Q t) : GG g Q S u :=
  @ex_intro MSt (fun (t2 : MSt) => Ex Cost (fun (c2 : Cost) => And (GEval g S u t2 c2) (Q t2))) t
    (@ex_intro Cost (fun (c2 : Cost) => And (GEval g S u t c2) (Q t)) c (@and_intro (GEval g S u t c) (Q t) e q))
theorem gg_elim {G} (Q : MSt -> Prop) (S : Stmt) (u : MSt) (k : GG g Q S u) (R : Prop) (f : forall (t : MSt) (c : Cost), GEval g S u t c -> Q t -> R) : R :=
  k R (fun (t : MSt) (h : Ex Cost (fun (c : Cost) => And (GEval g S u t c) (Q t))) =>
    h R (fun (c : Cost) (p : And (GEval g S u t c) (Q t)) => f t c (@and_left (GEval g S u t c) (Q t) p) (@and_right (GEval g S u t c) (Q t) p)))
theorem gg_seq {G} (Q R : MSt -> Prop) (a b : Stmt) (u : MSt) (k1 : GG g R a u) (k2 : forall (t : MSt), R t -> GG g Q b t) : GG g Q (sseq a b) u :=
  gg_elim g R a u k1 (GG g Q (sseq a b) u) (fun (t : MSt) (c : Cost) (e : GEval g a u t c) (r : R t) =>
    gg_elim g Q b t (k2 t r) (GG g Q (sseq a b) u) (fun (t2 : MSt) (c2 : Cost) (e2 : GEval g b t t2 c2) (q : Q t2) =>
      gg_intro g Q (sseq a b) u t2 (costAdd c c2) (@g_seq g a b u t t2 c c2 e e2) q))
theorem gg_straight {G} (Q : MSt -> Prop) (S : Stmt) (u : MSt) (ok : GOk g S u) (q : Q (srun S u)) : GG g Q S u :=
  gg_intro g Q S u (srun S u) (scost S) (@gstraight g S u ok) q
theorem gg_sseqs {G} (Q : MSt -> Prop) (S b : Stmt) (u : MSt) (ok : GOk g S u) (k : GG g Q b (srun S u)) : GG g Q (sseq S b) u :=
  gg_seq g Q (fun (t : MSt) => Eq MSt t (srun S u)) S b u (gg_straight g (fun (t : MSt) => Eq MSt t (srun S u)) S u ok (eq_refl (srun S u)))
    (fun (t : MSt) (e : Eq MSt t (srun S u)) => @eq_subst MSt (srun S u) t (fun (z : MSt) => GG g Q b z) (@eq_symm MSt t (srun S u) e) k)
theorem gg_ifz_z {G} (Q : MSt -> Prop) (r : Nat) (a b : Stmt) (u : MSt) (hz : Eq Nat (sregs u r) zero) (k : GG g Q a u) : GG g Q (sifz r a b) u :=
  gg_elim g Q a u k (GG g Q (sifz r a b) u) (fun (t : MSt) (c : Cost) (e : GEval g a u t c) (q : Q t) =>
    gg_intro g Q (sifz r a b) u t (costAdd brC c) (@g_ifz_z g r a b u t c hz e) q)
theorem gg_ifz_nz {G} (Q : MSt -> Prop) (r : Nat) (a b : Stmt) (u : MSt) (hn : Not (Eq Nat (sregs u r) zero)) (k : GG g Q b u) : GG g Q (sifz r a b) u :=
  gg_elim g Q b u k (GG g Q (sifz r a b) u) (fun (t : MSt) (c : Cost) (e : GEval g b u t c) (q : Q t) =>
    gg_intro g Q (sifz r a b) u t (costAdd (costAdd brC c) brC) (@g_ifz_nz g r a b u t c hn e) q)
theorem gg_skip {G} (Q : MSt -> Prop) (u : MSt) (q : Q u) : GG g Q sskip u := gg_intro g Q sskip u u c0 (@g_skip g u) q
# Exact loop rule (Lean gwhile_exact) as a GG step.
theorem gg_while {G} (r : Nat) (body : Stmt) (c : Cost) (I : Nat -> MSt -> Prop)
    (h0 : forall (st : MSt), I zero st -> Eq Nat (sregs st r) zero)
    (hs : forall (k : Nat) (st : MSt), I (succ k) st -> And (Not (Eq Nat (sregs st r) zero)) (Ex MSt (fun (st2 : MSt) => And (GEval g body st st2 c) (I k st2))))
    (n : Nat) (u : MSt) (h : I n u) : GG g (I zero) (swhile r body) u :=
  @gwhile_exact g r body c I h0 hs n u h (GG g (I zero) (swhile r body) u)
    (fun (t : MSt) (p : And (GEval g (swhile r body) u t (costAdd (nsm n (costAdd (costAdd brC c) brC)) brC)) (I zero t)) =>
      gg_intro g (I zero) (swhile r body) u t (costAdd (nsm n (costAdd (costAdd brC c) brC)) brC)
        (@and_left (GEval g (swhile r body) u t (costAdd (nsm n (costAdd (costAdd brC c) brC)) brC)) (I zero t) p)
        (@and_right (GEval g (swhile r body) u t (costAdd (nsm n (costAdd (costAdd brC c) brC)) brC)) (I zero t) p))
# The machine run of the compiled code is that guarded run.
theorem gg_contract {G} (Q : MSt -> Prop) (S : Stmt) (u t : MSt) (c : Cost) (k : GG g Q S u)
    (run : Steps (compile S) (ofNat zero) u (ofNat (ilen (compile S))) t c) : And (GEval g S u t c) (Q t) :=
  gg_elim g Q S u k (And (GEval g S u t c) (Q t)) (fun (v : MSt) (d : Cost) (e : GEval g S u v d) (q : Q v) =>
    @machine_eq_source S u v t d c (@geval_eval g S u v d e) run (And (GEval g S u t c) (Q t))
      (fun (et : Eq MSt t v) (ec : Eq Cost c d) =>
        @eq_subst MSt v t (fun (z : MSt) => And (GEval g S u z c) (Q z)) (@eq_symm MSt t v et)
          (@eq_subst Cost d c (fun (z : Cost) => And (GEval g S u v z) (Q v)) (@eq_symm Cost c d ec) (@and_intro (GEval g S u v d) (Q v) e q))))
theorem gg_steps {G} (Q : MSt -> Prop) (S : Stmt) (u : MSt) (k : GG g Q S u) :
    Ex MSt (fun (t : MSt) => Ex Cost (fun (c : Cost) => Steps (compile S) (ofNat zero) u (ofNat (ilen (compile S))) t c)) :=
  gg_elim g Q S u k (Ex MSt (fun (t : MSt) => Ex Cost (fun (c : Cost) => Steps (compile S) (ofNat zero) u (ofNat (ilen (compile S))) t c)))
    (fun (t : MSt) (c : Cost) (e : GEval g S u t c) (q : Q t) =>
      @ex_intro MSt (fun (t2 : MSt) => Ex Cost (fun (c2 : Cost) => Steps (compile S) (ofNat zero) u (ofNat (ilen (compile S))) t2 c2)) t
        (@ex_intro Cost (fun (c2 : Cost) => Steps (compile S) (ofNat zero) u (ofNat (ilen (compile S))) t c2) c (@compile_run S u t c (@geval_eval g S u t c e))))
""")
P("""theorem gg_mono (g : Basic -> MSt -> Prop) (Q R : MSt -> Prop) (S : Stmt) (u : MSt) (k : GG g Q S u) (f : forall (t : MSt), Q t -> R t) : GG g R S u :=
  gg_elim g Q S u k (GG g R S u) (fun (t : MSt) (c : Cost) (e : GEval g S u t c) (q : Q t) => gg_intro g R S u t c e (f t q))

# ---- Lean `Safe`: byte accesses only inside the live prefix of the granted window.
def kpIn : Nat -> Nat -> Nat -> Nat -> Prop := fun (base size n x : Nat) => And (Le base x) (And (Lt x (add base size)) (Lt x (add base n)))
def kpSafeG : Prop -> Nat -> Nat -> Nat -> Nat -> Nat -> Basic -> MSt -> Prop := fun (V : Prop) (sb ss db ds n : Nat) (b : Basic) =>
  basicRec (fun (x : Basic) => MSt -> Prop)
    (fun (rd k : Nat) (t : MSt) => Truth) (fun (rd a c : Nat) (t : MSt) => Truth) (fun (rd a c : Nat) (t : MSt) => Truth)
    (fun (rd ra : Nat) (t : MSt) => Falsity) (fun (ra rs : Nat) (t : MSt) => Falsity) (fun (t : MSt) => Truth)
    (fun (k : SW) (rd ra : Nat) (t : MSt) => swRec (fun (q : SW) => Prop) (And V (kpIn sb ss n (sregs t ra))) Falsity Falsity k)
    (fun (k : SW) (ra rs : Nat) (t : MSt) => swRec (fun (q : SW) => Prop) (And V (kpIn db ds n (sregs t ra))) Falsity Falsity k) b
theorem kp_in_win (base size n i : Nat) (hi : Lt i n) (hs : Le n size) : kpIn base size n (add base i) :=
""" + "  " + mk(["(Le base (add base i))","(Lt (add base i) (add base size))","(Lt (add base i) (add base n))"],
  ["(bn_leb_add base i)","(bn_leb_add_mono_left base (succ i) size (bn_leb_trans (succ i) n size hi hs))","(bn_leb_add_mono_left base (succ i) n hi)"]) + """
theorem kp_in_rw (base size n x y : Nat) (e : Eq Nat x y) (h : kpIn base size n y) : kpIn base size n x :=
  @eq_subst Nat y x (fun (z : Nat) => kpIn base size n z) (@eq_symm Nat x y e) h
# Disjoint windows: the source byte is never already overwritten.
def kpApart : Nat -> Nat -> Nat -> Nat -> Prop := fun (sb ss db ds : Nat) => Or (Le (add sb ss) db) (Le (add db ds) sb)
theorem kp_fresh_in (sb ss db ds i : Nat) (ap : kpApart sb ss db ds) (his : Lt i ss) (hid : Lt i ds) : Not (And (Le db (add sb i)) (Lt (add sb i) (add db i))) :=
  fun (h : And (Le db (add sb i)) (Lt (add sb i) (add db i))) => ap Falsity
    (fun (c1 : Le (add sb ss) db) => bn_leb_anti db (add sb i) (@and_left (Le db (add sb i)) (Lt (add sb i) (add db i)) h)
       (bn_leb_trans (succ (add sb i)) (add sb ss) db (bn_leb_add_mono_left sb (succ i) ss his) c1))
    (fun (c2 : Le (add db ds) sb) => bn_leb_anti (add sb i) (add sb i) (bn_leb_refl (add sb i))
       (bn_leb_trans (succ (add sb i)) (add db i) (add sb i) (@and_right (Le db (add sb i)) (Lt (add sb i) (add db i)) h)
         (bn_leb_trans (add db i) (add db ds) (add sb i) (bn_leb_add_mono_left db i ds (lt_le i ds hid))
           (bn_leb_trans (add db ds) sb (add sb i) c2 (bn_leb_add sb i)))))
theorem kp_fresh (sb ss db ds : Nat) (M : BtMem) (i : Nat) (ap : kpApart sb ss db ds) (his : Lt i ss) (hid : Lt i ds) :
    Eq Nat (kpCp sb db M i (add sb i)) (M (add sb i)) :=
  kp_cp_out sb db M i (add sb i) (kp_fresh_in sb ss db ds i ap his hid)
# Memory half of one loop iteration.
def KMS : Nat -> Nat -> BtMem -> Nat -> Heap -> Nat -> Nat -> Prop := fun (sb db : Nat) (M : BtMem) (i : Nat) (sm : Heap) (a20 a21 : Nat) =>
  forall (a : Nat), Eq Nat (upd sm (natDiv a21 eight) (putB (sm (natDiv a21 eight)) (natMod a21 eight) (swBytes b1) (getB (sm (natDiv a20 eight)) (natMod a20 eight) (swBytes b1))) a) (wordView (kpCp sb db M (succ i)) a)
theorem kp_mem_step0 (sb db : Nat) (M : BtMem) (wf : WF b256 M) (i : Nat) (sm : Heap) (hm : forall (a : Nat), Eq Nat (sm a) (wordView (kpCp sb db M i) a))
    (fresh : Eq Nat (kpCp sb db M i (add sb i)) (M (add sb i))) : KMS sb db M i sm (add sb i) (add db i) :=
  fun (a : Nat) =>
    @eq_subst Nat (kpCp sb db M i (add sb i)) (getB (sm (natDiv (add sb i) eight)) (natMod (add sb i) eight) (swBytes b1))
      (fun (z : Nat) => Eq Nat (upd sm (natDiv (add db i) eight) (putB (sm (natDiv (add db i) eight)) (natMod (add db i) eight) (swBytes b1) z) a) (wordView (kpCp sb db M (succ i)) a))
      (@eq_symm Nat (getB (sm (natDiv (add sb i) eight)) (natMod (add sb i) eight) (swBytes b1)) (kpCp sb db M i (add sb i)) (kp_ld (kpCp sb db M i) (kp_cp_wf sb db M wf i) sm hm (add sb i)))
      (@eq_trans Nat (upd sm (natDiv (add db i) eight) (putB (sm (natDiv (add db i) eight)) (natMod (add db i) eight) (swBytes b1) (kpCp sb db M i (add sb i))) a)
        (wordView (upd (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i))) a) (wordView (kpCp sb db M (succ i)) a)
        (kp_st (kpCp sb db M i) sm hm (add db i) (kpCp sb db M i (add sb i)) (kp_cp_wf sb db M wf i (add sb i)) a)
        (kp_wv_ext (upd (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i))) (kpCp sb db M (succ i)) (kp_next sb db M i fresh) a))
theorem kp_mem_step (sb db : Nat) (M : BtMem) (wf : WF b256 M) (i : Nat) (sm : Heap) (a20 a21 : Nat) (e20 : Eq Nat a20 (add sb i)) (e21 : Eq Nat a21 (add db i))
    (hm : forall (a : Nat), Eq Nat (sm a) (wordView (kpCp sb db M i) a)) (fresh : Eq Nat (kpCp sb db M i (add sb i)) (M (add sb i))) : KMS sb db M i sm a20 a21 :=
  @eq_subst Nat (add sb i) a20 (fun (z : Nat) => KMS sb db M i sm z a21) (@eq_symm Nat a20 (add sb i) e20)
    (@eq_subst Nat (add db i) a21 (fun (z : Nat) => KMS sb db M i sm (add sb i) z) (@eq_symm Nat a21 (add db i) e21)
      (kp_mem_step0 sb db M wf i sm hm fresh))
theorem kp_sub1 (a b k : Nat) (ea : Eq Nat a (succ k)) (eb : Eq Nat b one) : Eq Nat (natSub a b) k :=
  @eq_subst Nat (succ k) a (fun (z : Nat) => Eq Nat (natSub z b) k) (@eq_symm Nat a (succ k) ea)
    (@eq_subst Nat one b (fun (z : Nat) => Eq Nat (natSub (succ k) z) k) (@eq_symm Nat b one eb) (eq_refl k))
theorem kp_add1 (a b x : Nat) (ea : Eq Nat a x) (eb : Eq Nat b one) : Eq Nat (add a b) (succ x) :=
  @eq_subst Nat x a (fun (z : Nat) => Eq Nat (add z b) (succ x)) (@eq_symm Nat a x ea)
    (@eq_subst Nat one b (fun (z : Nat) => Eq Nat (add x z) (succ x)) (@eq_symm Nat b one eb) (eq_refl (succ x)))
""")
def KI(i,k,t):
    return [f"(Eq Nat (add {i} {k}) n)", f"(Eq Nat (sregs {t} zero) {k})", f"(Eq Nat (sregs {t} kc16) n)", f"(Eq Nat (sregs {t} kc17) one)",
            f"(Eq Nat (sregs {t} kc20) (add sb {i}))", f"(Eq Nat (sregs {t} kc21) (add db {i}))", f"(forall (a : Nat), Eq Nat (smem {t} a) (wordView (kpCp sb db M {i}) a))"]
P(f"""# Lean `Inv`, with the number of copied bytes i = n - k as a witness.
def kpKI : Nat -> Nat -> BtMem -> Nat -> Nat -> Nat -> MSt -> Prop := fun (sb db : Nat) (M : BtMem) (n i k : Nat) (t : MSt) =>
  {AND(KI('i','k','t'))}
def kpI : Nat -> Nat -> BtMem -> Nat -> Nat -> MSt -> Prop := fun (sb db : Nat) (M : BtMem) (n k : Nat) (t : MSt) => Ex Nat (fun (i : Nat) => kpKI sb db M n i k t)
""")
ts = KI('i','(succ k)','t')
h = lambda j: pr(ts, j, "h")
SG = "(kpSafeG V sb ss db ds n)"
t1 = "(execB (ldw b1 kc18 kc20) t)"
u = "(srun kpMove t)"
him = f"(@eq_symm Nat (add (succ i) k) n (@eq_trans Nat (add (succ i) k) (succ (add i k)) n (succ_add k i) {h(0)}))"
hin = f"(bn_leb_of {him})"   # Lt i n : leb (succ i) n
# need @bn_leb_of with implicits
hin = f"(@bn_leb_of (succ i) n k {him})"
his = f"(bn_leb_trans (succ i) n ss {hin} hss)"
hid = f"(bn_leb_trans (succ i) n ds {hin} hds)"
G1 = f"(And V (kpIn sb ss n (sregs t kc20)))"
G2 = f"(And V (kpIn db ds n (sregs {t1} kc21)))"
g1 = f"(@and_intro V (kpIn sb ss n (sregs t kc20)) v (kp_in_rw sb ss n (sregs t kc20) (add sb i) {h(4)} (kp_in_win sb ss n i {hin} hss)))"
g2 = f"(@and_intro V (kpIn db ds n (sregs {t1} kc21)) v (kp_in_rw db ds n (sregs {t1} kc21) (add db i) {h(5)} (kp_in_win db ds n i {hin} hds)))"
ok = mk([G1,G2,"Truth","Truth","Truth"],[g1,g2,"truth","truth","truth"])
nts = KI('(succ i)','k',u)
post = mk(nts, [
  f"(@eq_trans Nat (add (succ i) k) (succ (add i k)) n (succ_add k i) {h(0)})",
  f"(kp_sub1 (sregs t zero) (sregs t kc17) k {h(1)} {h(3)})",
  h(2), h(3),
  f"(kp_add1 (sregs t kc20) (sregs t kc17) (add sb i) {h(4)} {h(3)})",
  f"(kp_add1 (sregs t kc21) (sregs t kc17) (add db i) {h(5)} {h(3)})",
  f"(kp_mem_step sb db M wf i (smem t) (sregs t kc20) (sregs t kc21) {h(4)} {h(5)} {h(6)} (kp_fresh sb ss db ds M i ap {his} {hid}))"])
EXU = f"(Ex MSt (fun (st2 : MSt) => And (GEval {SG} kpMove t st2 (scost kpMove)) (kpI sb db M n k st2)))"
P(f"""# Lean `step`.
theorem kp_step (V : Prop) (v : V) (sb ss db ds : Nat) (M : BtMem) (wf : WF b256 M) (n : Nat) (hss : Le n ss) (hds : Le n ds) (ap : kpApart sb ss db ds) :
    forall (k : Nat) (t : MSt), kpI sb db M n (succ k) t -> And (Not (Eq Nat (sregs t zero) zero)) {EXU} :=
  fun (k : Nat) (t : MSt) (hx : kpI sb db M n (succ k) t) => hx (And (Not (Eq Nat (sregs t zero) zero)) {EXU})
    (fun (i : Nat) (h : kpKI sb db M n i (succ k) t) =>
      @and_intro (Not (Eq Nat (sregs t zero) zero)) {EXU}
        (fun (e : Eq Nat (sregs t zero) zero) => succ_ne_zero k Falsity (@eq_trans Nat (succ k) (sregs t zero) zero (@eq_symm Nat (sregs t zero) (succ k) {h(1)}) e))
        (@ex_intro MSt (fun (st2 : MSt) => And (GEval {SG} kpMove t st2 (scost kpMove)) (kpI sb db M n k st2)) {u}
          (@and_intro (GEval {SG} kpMove t {u} (scost kpMove)) (kpI sb db M n k {u})
            (@gstraight {SG} kpMove t {ok})
            (@ex_intro Nat (fun (j : Nat) => kpKI sb db M n j k {u}) (succ i) {post}))))
""")

OKT = ["(Not (Eq Nat (sregs s zero) zero))","(Le (sregs s zero) (kpBm m s))","(Le (sregs s zero) (sregs s one))","(Le (sregs s one) (sregs s zero))"]
P(f"""# Lean `pass`: the setup's clamp test, in closed form.
def kpA : Nat -> MSt -> Nat := fun (m : Nat) (s : MSt) => natSub m (natSub m (sregs s two))
def kpBm : Nat -> MSt -> Nat := fun (m : Nat) (s : MSt) => natSub (kpA m s) (natSub (kpA m s) (sregs s three))
def kpOkG : Nat -> MSt -> Prop := fun (m : Nat) (s : MSt) => {AND(OKT)}
# Lean `transfer_run` postcondition: receipt n and the first n bytes copied.
def kpR : Nat -> Nat -> BtMem -> Nat -> MSt -> Prop := fun (sb db : Nat) (M : BtMem) (n : Nat) (t : MSt) =>
  And (Eq Nat (sregs t kc16) n) (forall (a : Nat), Eq Nat (smem t a) (wordView (kpCp sb db M n) a))
theorem kp_view0 (sb db : Nat) (M : BtMem) (sm : Heap) (view : forall (a : Nat), Eq Nat (sm a) (wordView M a)) (a : Nat) : Eq Nat (sm a) (wordView (kpCp sb db M zero) a) :=
  @eq_trans Nat (sm a) (wordView M a) (wordView (kpCp sb db M zero) a) (view a)
    (kp_wv_ext M (kpCp sb db M zero) (fun (x : Nat) => @eq_symm Nat (kpCp sb db M zero x) (M x) (kp_cp0 sb db M x)) a)
""")
SG = "(kpSafeG V sb ss db ds (sregs s zero))"
u0 = "(srun (kpSetup m sb db) s)"
SETOK = mk(["Truth"]*11, ["truth"]*11)
R19 = "(sifz kc19 kpDeliver sskip)"; R18 = f"(sifz kc18 {R19} sskip)"; R17 = f"(sifz kc17 {R18} sskip)"
n = "(sregs s zero)"
ok = lambda j: pr(OKT, j, "ok")
Q = f"(kpR sb db M {n})"
u1 = f"(srun (sbasic (iadd kc16 zero kc16)) {u0})"
u2 = f"(srun (sbasic (li kc17 one)) {u1})"
ki = lambda i,k,t: KI(i,k,t)
def kiT(i,k,t): return AND(KI(i,k,t)).replace(" n)", f" {n})")
# KI uses free n/sb/db/M; instantiate n textually
def KIn(i,k,t): return [x.replace(" n)", f" {n})") for x in KI(i,k,t)]
hA = f"(sub_le (natSub m (sregs s two)) m)"
hB = f"(sub_le (natSub (kpA m s) (sregs s three)) (kpA m s))"
hnm = f"(bn_leb_trans {n} (kpBm m s) m {ok(1)} (bn_leb_trans (kpBm m s) (kpA m s) m {hB} {hA}))"
hns = f"(bn_leb_trans {n} m ss {hnm} hms)"
hnd = f"(bn_leb_trans {n} m ds {hnm} hmd)"
init = mk(KIn("zero",n,u2), [f"(zero_add {n})", f"(eq_refl {n})", f"(eq_refl {n})", "(eq_refl one)", "(eq_refl sb)", "(eq_refl db)", f"(kp_view0 sb db M (smem s) view)"])
fin_ts = KIn("i","zero","t")
fin = (f"(fun (t : MSt) (hx : kpI sb db M {n} zero t) => hx ({Q} t) (fun (i : Nat) (h : kpKI sb db M {n} i zero t) =>\n"
       f"    @and_intro (Eq Nat (sregs t kc16) {n}) (forall (a : Nat), Eq Nat (smem t a) (wordView (kpCp sb db M {n}) a)) {pr(fin_ts,2,'h')}\n"
       f"      (@eq_subst Nat i {n} (fun (z : Nat) => forall (a : Nat), Eq Nat (smem t a) (wordView (kpCp sb db M z) a)) {pr(fin_ts,0,'h')} {pr(fin_ts,6,'h')})))")
h0 = f"(fun (st : MSt) (hx : kpI sb db M {n} zero st) => hx (Eq Nat (sregs st zero) zero) (fun (i : Nat) (h : kpKI sb db M {n} i zero st) => {pr(KIn('i','zero','st'),1,'h')}))"
DEL = (f"(gg_sseqs {SG} {Q} (sbasic (iadd kc16 zero kc16)) (sseq (sbasic (li kc17 one)) (swhile zero kpMove)) {u0} truth\n"
       f"   (gg_sseqs {SG} {Q} (sbasic (li kc17 one)) (swhile zero kpMove) {u1} truth\n"
       f"    (gg_mono {SG} (kpI sb db M {n} zero) {Q} (swhile zero kpMove) {u2}\n"
       f"      (gg_while {SG} zero kpMove (scost kpMove) (kpI sb db M {n}) {h0} (kp_step V v sb ss db ds M wf {n} {hns} {hnd} ap) {n} {u2}\n"
       f"        (@ex_intro Nat (fun (i : Nat) => kpKI sb db M {n} i {n} {u2}) zero {init}))\n      {fin})))")
HYP = "(V : Prop) (m sb ss db ds : Nat) (M : BtMem) (wf : WF b256 M) (s : MSt) (view : forall (a : Nat), Eq Nat (smem s a) (wordView M a))"
P(f"""# Lean `transfer_run`, accepted case.
theorem kp_run_ok {HYP} (v : V) (hms : Le m ss) (hmd : Le m ds) (ap : kpApart sb ss db ds) (ok : kpOkG m s) :
    GG {SG} {Q} (kpTransferG m sb db) s :=
  gg_sseqs {SG} {Q} (kpSetup m sb db) kpCheck s {SETOK}
   (gg_ifz_nz {SG} {Q} zero sskip {R17} {u0} {ok(0)}
    (gg_ifz_z {SG} {Q} kc17 {R18} sskip {u0} (gp_le_sz {n} (kpBm m s) {ok(1)})
     (gg_ifz_z {SG} {Q} kc18 {R19} sskip {u0} (gp_le_sz {n} (sregs s one) {ok(2)})
      (gg_ifz_z {SG} {Q} kc19 kpDeliver sskip {u0} (gp_le_sz (sregs s one) {n} {ok(3)})
       {DEL}))))
""")
Q0 = "(kpR sb db M zero)"
POST = f"(@and_intro (Eq Nat (sregs {u0} kc16) zero) (forall (a : Nat), Eq Nat (smem {u0} a) (wordView (kpCp sb db M zero) a)) (eq_refl zero) (kp_view0 sb db M (smem s) view))"
SK = f"(gg_skip {SG} {Q0} {u0} {POST})"
def GGq(S): return f"(GG {SG} {Q0} {S} {u0})"
NZ = lambda r: f"(Not (Eq Nat (sregs {u0} {r}) zero))"
Z = lambda r: f"(Eq Nat (sregs {u0} {r}) zero)"
mkok = mk(OKT, ["hn0", f"(gp_sz_le {n} (kpBm m s) hz17)", f"(gp_sz_le {n} (sregs s one) hz18)", f"(gp_sz_le (sregs s one) {n} hz19)"])
K19 = f"(zero_or_nz (sregs {u0} kc19) {GGq(R19)} (fun (hz19 : {Z('kc19')}) => bad {mkok} {GGq(R19)}) (fun (hn19 : {NZ('kc19')}) => gg_ifz_nz {SG} {Q0} kc19 kpDeliver sskip {u0} hn19 {SK}))"
K18 = f"(zero_or_nz (sregs {u0} kc18) {GGq(R18)} (fun (hz18 : {Z('kc18')}) => gg_ifz_z {SG} {Q0} kc18 {R19} sskip {u0} hz18\n {K19}) (fun (hn18 : {NZ('kc18')}) => gg_ifz_nz {SG} {Q0} kc18 {R19} sskip {u0} hn18 {SK}))"
K17 = f"(zero_or_nz (sregs {u0} kc17) {GGq(R17)} (fun (hz17 : {Z('kc17')}) => gg_ifz_z {SG} {Q0} kc17 {R18} sskip {u0} hz17\n {K18}) (fun (hn17 : {NZ('kc17')}) => gg_ifz_nz {SG} {Q0} kc17 {R18} sskip {u0} hn17 {SK}))"
CHK = f"(sifz zero sskip {R17})"
K0 = f"(zero_or_nz (sregs {u0} zero) {GGq(CHK)} (fun (hz0 : {Z('zero')}) => gg_ifz_z {SG} {Q0} zero sskip {R17} {u0} hz0 {SK})\n (fun (hn0 : {NZ('zero')}) => gg_ifz_nz {SG} {Q0} zero sskip {R17} {u0} hn0\n {K17}))"
P(f"""# Lean `transfer_run`, rejected case: no byte is touched.
theorem kp_run_bad {HYP} (bad : Not (kpOkG m s)) : GG {SG} {Q0} (kpTransferG m sb db) s :=
  gg_sseqs {SG} {Q0} (kpSetup m sb db) kpCheck s {SETOK}
  {K0}
""")
P("""# ---- Lean-level statement: grants, channels and Valid.
# min via saturating subtraction (Lean Nat.sub_sub_eq_min).
theorem kp_subsub (a b : Nat) : Eq Nat (natSub a (natSub a b)) (nmin a b) :=
  bn_bit_cases (leb a b) (Eq Nat (natSub a (natSub a b)) (nmin a b))
    (fun (e : Eq Bit (leb a b) yes) => @eq_trans Nat (natSub a (natSub a b)) a (nmin a b)
       (@eq_subst Nat zero (natSub a b) (fun (z : Nat) => Eq Nat (natSub a z) a) (@eq_symm Nat (natSub a b) zero (sub_eq_zero b a e)) (eq_refl a))
       (@eq_symm Nat (nmin a b) a (@bn_pick_yes Nat (leb a b) a b e)))
    (fun (e : Eq Bit (leb a b) no) => @eq_trans Nat (natSub a (natSub a b)) b (nmin a b)
       (le_sub_of_add b a (natSub a b) (@eq_trans Nat (add b (natSub a b)) (add (natSub a b) b) a (add_comm b (natSub a b)) (sub_add_le b a (lt_le b a (bn_leb_no a b e)))))
       (@eq_symm Nat (nmin a b) b (@bn_pick_no Nat (leb a b) a b e)))
theorem kp_le_min (x a b : Nat) (ha : Le x a) (hb : Le x b) : Le x (nmin a b) :=
  bn_bit_cases (leb a b) (Le x (nmin a b))
    (fun (e : Eq Bit (leb a b) yes) => @eq_subst Nat a (nmin a b) (fun (z : Nat) => Le x z) (@eq_symm Nat (nmin a b) a (@bn_pick_yes Nat (leb a b) a b e)) ha)
    (fun (e : Eq Bit (leb a b) no) => @eq_subst Nat b (nmin a b) (fun (z : Nat) => Le x z) (@eq_symm Nat (nmin a b) b (@bn_pick_no Nat (leb a b) a b e)) hb)
theorem kp_min_l (x a b : Nat) (h : Le x (nmin a b)) : Le x a := bn_leb_trans x (nmin a b) a h (nmin_le_l a b)
theorem kp_min_r (x a b : Nat) (h : Le x (nmin a b)) : Le x b := bn_leb_trans x (nmin a b) b h (nmin_le_r a b)
theorem kp_le_rw (x a b : Nat) (e : Eq Nat a b) (h : Le x a) : Le x b := @eq_subst Nat a b (fun (z : Nat) => Le x z) e h
theorem kp_le_unrw (x a b : Nat) (e : Eq Nat a b) (h : Le x b) : Le x a := @eq_subst Nat b a (fun (z : Nat) => Le x z) (@eq_symm Nat a b e) h
theorem kp_bm (m : Nat) (s : MSt) : Eq Nat (kpBm m s) (nmin (nmin m (sregs s two)) (sregs s three)) :=
  @eq_trans Nat (kpBm m s) (nmin (kpA m s) (sregs s three)) (nmin (nmin m (sregs s two)) (sregs s three))
    (kp_subsub (kpA m s) (sregs s three))
    (@eq_congr Nat Nat (kpA m s) (nmin m (sregs s two)) (fun (z : Nat) => nmin z (sregs s three)) (kp_subsub m (sregs s two)))
""")
VT = ["(Lt zero (sregs s zero))","(Eq Nat (sregs s zero) (sregs s one))","(Le (sregs s zero) kp1500)","(Le (sregs s zero) ss)","(Le (sregs s zero) ds)","(Le (sregs s zero) (sregs s two))","(Le (sregs s zero) (sregs s three))"]
VB = ["(leb one (sregs s zero))","(beq (sregs s zero) (sregs s one))","(leb (sregs s zero) kp1500)","(leb (sregs s zero) ss)","(leb (sregs s zero) ds)","(leb (sregs s zero) (sregs s two))","(leb (sregs s zero) (sregs s three))"]
def ANDB(bs): return bs[0] if len(bs)==1 else f"(andB {bs[0]} {ANDB(bs[1:])})"
v = lambda j: pr(VT, j, "h")
s0 = "(sregs s zero)"; CL = "(kpClamp ss ds)"
bmin = f"(nmin (nmin {CL} (sregs s two)) (sregs s three))"
# Valid -> OkG
OKC = [t.replace(' m s)', f' {CL} s)') for t in OKT]
v2ok = mk(OKC, [
  f"(fun (e : Eq Nat {s0} zero) => lt_irrefl zero Falsity (@eq_subst Nat {s0} zero (fun (z : Nat) => Lt zero z) e {v(0)}))",
  f"(kp_le_unrw {s0} (kpBm {CL} s) {bmin} (kp_bm {CL} s) (kp_le_min {s0} (nmin {CL} (sregs s two)) (sregs s three) (kp_le_min {s0} {CL} (sregs s two) (kp_le_min {s0} kp1500 (nmin ss ds) {v(2)} (kp_le_min {s0} ss ds {v(3)} {v(4)})) {v(5)}) {v(6)}))",
  f"(le_of_eq {s0} (sregs s one) {v(1)})",
  f"(le_of_eq (sregs s one) {s0} (@eq_symm Nat {s0} (sregs s one) {v(1)}))"])
o_ = lambda j: pr(OKC, j, "ok")
hb = f"(kp_le_rw {s0} (kpBm {CL} s) {bmin} (kp_bm {CL} s) {o_(1)})"
hcl = f"(kp_min_l {s0} {CL} (sregs s two) (kp_min_l {s0} (nmin {CL} (sregs s two)) (sregs s three) {hb}))"
hmn = f"(kp_min_r {s0} kp1500 (nmin ss ds) {hcl})"
ok2v = mk(VT, [
  f"(nat_cases {s0} (fun (z : Nat) => Not (Eq Nat z zero) -> Lt zero z) (fun (a : Not (Eq Nat zero zero)) => a (eq_refl zero) (Lt zero zero)) (fun (k : Nat) (a : Not (Eq Nat (succ k) zero)) => le_zero k) {o_(0)})",
  f"(le_antisymm {s0} (sregs s one) {o_(2)} {o_(3)})",
  f"(kp_min_l {s0} kp1500 (nmin ss ds) {hcl})",
  f"(kp_min_l {s0} ss ds {hmn})", f"(kp_min_r {s0} ss ds {hmn})",
  f"(kp_min_r {s0} {CL} (sregs s two) (kp_min_l {s0} (nmin {CL} (sregs s two)) (sregs s three) {hb}))",
  f"(kp_min_r {s0} (nmin {CL} (sregs s two)) (sregs s three) {hb})"])
# bits
def b2p(bs, ts, h):
    out=[]; cur=h
    for j in range(len(bs)):
        if j==len(bs)-1: out.append(cur); break
        out.append(f"(andB_left {bs[j]} {ANDB(bs[j+1:])} {cur})")
        cur=f"(andB_right {bs[j]} {ANDB(bs[j+1:])} {cur})"
    return out
bp = b2p(VB, VT, "e")
bp[1] = f"(gp_beq_eq {s0} (sregs s one) {bp[1]})"
def p2b(bs, ps):
    if len(bs)==1: return ps[0]
    return f"(@andB_yes {bs[0]} {ANDB(bs[1:])} {ps[0]} {p2b(bs[1:],ps[1:])})"
pb = [v(j) for j in range(7)]; pb[1] = f"(gp_beq_yes {s0} (sregs s one) {v(1)})"
P(f"""# Lean `Valid p s` (Channel src size ss, dst size ds) and its decision.
def kpValid : Nat -> Nat -> MSt -> Prop := fun (ss ds : Nat) (s : MSt) => {AND(VT)}
def kpValidB : Nat -> Nat -> MSt -> Bit := fun (ss ds : Nat) (s : MSt) => {ANDB(VB)}
theorem kp_valid_b (ss ds : Nat) (s : MSt) (e : Eq Bit (kpValidB ss ds s) yes) : kpValid ss ds s := {mk(VT, bp)}
theorem kp_b_valid (ss ds : Nat) (s : MSt) (h : kpValid ss ds s) : Eq Bit (kpValidB ss ds s) yes := {p2b(VB, pb)}
theorem kp_valid_ok (ss ds : Nat) (s : MSt) (h : kpValid ss ds s) : kpOkG {CL} s := {v2ok}
theorem kp_ok_valid (ss ds : Nat) (s : MSt) (ok : kpOkG {CL} s) : kpValid ss ds s := {ok2v}
# Lean `count`.
def kpCount : Nat -> Nat -> MSt -> Nat := fun (ss ds : Nat) (s : MSt) => pick Nat (kpValidB ss ds s) (sregs s zero) zero
""")
P("""# Lean `Channel`: distinct owners and offset + size <= 4096 make the windows apart.
theorem kp_mul_up (a : Nat) : forall (d : Nat), Le (mul kp4096 a) (mul kp4096 (add a d)) :=
  natInd (fun (d : Nat) => Le (mul kp4096 a) (mul kp4096 (add a d))) (le_refl (mul kp4096 a))
    (fun (d : Nat) (ih : Le (mul kp4096 a) (mul kp4096 (add a d))) => le_trans (mul kp4096 a) (mul kp4096 (add a d)) (add (mul kp4096 (add a d)) kp4096) ih (le_add_r (mul kp4096 (add a d)) kp4096))
theorem kp_mul_mono (a b : Nat) (h : Le a b) : Le (mul kp4096 a) (mul kp4096 b) :=
  @eq_subst Nat (add a (natSub b a)) b (fun (z : Nat) => Le (mul kp4096 a) (mul kp4096 z))
    (@eq_trans Nat (add a (natSub b a)) (add (natSub b a) a) b (add_comm a (natSub b a)) (sub_add_le a b h)) (kp_mul_up a (natSub b a))
theorem kp_apart1 (so sf ss dn df : Nat) (lt : Lt so dn) (fs : Le (add sf ss) kp4096) : Le (add (kpBase so sf) ss) (kpBase dn df) :=
  le_trans (add (kpBase so sf) ss) (mul kp4096 dn) (kpBase dn df)
    (le_trans (add (kpBase so sf) ss) (mul kp4096 (succ so)) (mul kp4096 dn)
      (@eq_subst Nat (add (mul kp4096 so) (add sf ss)) (add (kpBase so sf) ss) (fun (z : Nat) => Le z (mul kp4096 (succ so))) (@eq_symm Nat (add (kpBase so sf) ss) (add (mul kp4096 so) (add sf ss)) (add_assoc (mul kp4096 so) sf ss))
        (add_le_add_l (add sf ss) kp4096 (mul kp4096 so) fs))
      (kp_mul_mono (succ so) dn lt))
    (le_add_r (mul kp4096 dn) df)
theorem kp_apart (so sf ss dn df ds : Nat) (ne : Not (Eq Nat so dn)) (fs : Le (add sf ss) kp4096) (fd : Le (add df ds) kp4096) : kpApart (kpBase so sf) ss (kpBase dn df) ds :=
  lt_or_le so dn (kpApart (kpBase so sf) ss (kpBase dn df) ds)
    (fun (l : Lt so dn) => @or_inl (Le (add (kpBase so sf) ss) (kpBase dn df)) (Le (add (kpBase dn df) ds) (kpBase so sf)) (kp_apart1 so sf ss dn df l fs))
    (fun (l : Le dn so) => lt_or_le dn so (kpApart (kpBase so sf) ss (kpBase dn df) ds)
      (fun (l2 : Lt dn so) => @or_inr (Le (add (kpBase so sf) ss) (kpBase dn df)) (Le (add (kpBase dn df) ds) (kpBase so sf)) (kp_apart1 dn df ds so sf l2 fd))
      (fun (l2 : Le so dn) => ne (le_antisymm so dn l2 l) (kpApart (kpBase so sf) ss (kpBase dn df) ds)))
""")
P("""# Lean `transfer_run`: total, guarded, with receipt `count` and the copy.
theorem kp_clamp_s (ss ds : Nat) : Le (kpClamp ss ds) ss := bn_leb_trans (kpClamp ss ds) (nmin ss ds) ss (nmin_le_r kp1500 (nmin ss ds)) (nmin_le_l ss ds)
theorem kp_clamp_d (ss ds : Nat) : Le (kpClamp ss ds) ds := bn_leb_trans (kpClamp ss ds) (nmin ss ds) ds (nmin_le_r kp1500 (nmin ss ds)) (nmin_le_r ss ds)
def kpSafe : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> MSt -> Basic -> MSt -> Prop := fun (so sf ss dn df ds : Nat) (s : MSt) => kpSafeG (kpValid ss ds s) (kpBase so sf) ss (kpBase dn df) ds (sregs s zero)
theorem kp_run (so sf ss dn df ds : Nat) (M : BtMem) (wf : WF b256 M) (s : MSt) (view : forall (a : Nat), Eq Nat (smem s a) (wordView M a)) (ne : Not (Eq Nat so dn)) (fs : Le (add sf ss) kp4096) (fd : Le (add df ds) kp4096) :
    GG (kpSafe so sf ss dn df ds s) (kpR (kpBase so sf) (kpBase dn df) M (kpCount ss ds s)) (kpTransfer so sf ss dn df ds) s :=
  bn_bit_cases (kpValidB ss ds s) (GG (kpSafe so sf ss dn df ds s) (kpR (kpBase so sf) (kpBase dn df) M (kpCount ss ds s)) (kpTransfer so sf ss dn df ds) s)
    (fun (e : Eq Bit (kpValidB ss ds s) yes) =>
      @eq_subst Nat (sregs s zero) (kpCount ss ds s) (fun (z : Nat) => GG (kpSafe so sf ss dn df ds s) (kpR (kpBase so sf) (kpBase dn df) M z) (kpTransfer so sf ss dn df ds) s)
        (@eq_symm Nat (kpCount ss ds s) (sregs s zero) (@bn_pick_yes Nat (kpValidB ss ds s) (sregs s zero) zero e))
        (kp_run_ok (kpValid ss ds s) (kpClamp ss ds) (kpBase so sf) ss (kpBase dn df) ds M wf s view (kp_valid_b ss ds s e) (kp_clamp_s ss ds) (kp_clamp_d ss ds) (kp_apart so sf ss dn df ds ne fs fd) (kp_valid_ok ss ds s (kp_valid_b ss ds s e))))
    (fun (e : Eq Bit (kpValidB ss ds s) no) =>
      @eq_subst Nat zero (kpCount ss ds s) (fun (z : Nat) => GG (kpSafe so sf ss dn df ds s) (kpR (kpBase so sf) (kpBase dn df) M z) (kpTransfer so sf ss dn df ds) s)
        (@eq_symm Nat (kpCount ss ds s) zero (@bn_pick_no Nat (kpValidB ss ds s) (sregs s zero) zero e))
        (kp_run_bad (kpValid ss ds s) (kpClamp ss ds) (kpBase so sf) ss (kpBase dn df) ds M wf s view
          (fun (ok : kpOkG (kpClamp ss ds) s) => yes_ne_no (@eq_trans Bit yes (kpValidB ss ds s) no (@eq_symm Bit (kpValidB ss ds s) yes (kp_b_valid ss ds s (kp_ok_valid ss ds s ok))) e))))
# Lean `terminates`.
theorem kp_terminates (so sf ss dn df ds : Nat) (M : BtMem) (wf : WF b256 M) (s : MSt) (view : forall (a : Nat), Eq Nat (smem s a) (wordView M a)) (ne : Not (Eq Nat so dn)) (fs : Le (add sf ss) kp4096) (fd : Le (add df ds) kp4096) :
    Ex MSt (fun (t : MSt) => Ex Cost (fun (c : Cost) => Steps (kpCode so sf ss dn df ds) (ofNat zero) s (ofNat (ilen (kpCode so sf ss dn df ds))) t c)) :=
  gg_steps (kpSafe so sf ss dn df ds s) (kpR (kpBase so sf) (kpBase dn df) M (kpCount ss ds s)) (kpTransfer so sf ss dn df ds) s (kp_run so sf ss dn df ds M wf s view ne fs fd)
# Lean `contract`: every machine run of the code is the guarded run, with receipt and copy.
theorem kp_contract (so sf ss dn df ds : Nat) (M : BtMem) (wf : WF b256 M) (s t : MSt) (c : Cost) (run : Steps (kpCode so sf ss dn df ds) (ofNat zero) s (ofNat (ilen (kpCode so sf ss dn df ds))) t c) (view : forall (a : Nat), Eq Nat (smem s a) (wordView M a)) (ne : Not (Eq Nat so dn)) (fs : Le (add sf ss) kp4096) (fd : Le (add df ds) kp4096) :
    And (GEval (kpSafe so sf ss dn df ds s) (kpTransfer so sf ss dn df ds) s t c) (kpR (kpBase so sf) (kpBase dn df) M (kpCount ss ds s) t) :=
  gg_contract (kpSafe so sf ss dn df ds s) (kpR (kpBase so sf) (kpBase dn df) M (kpCount ss ds s)) (kpTransfer so sf ss dn df ds) s t c (kp_run so sf ss dn df ds M wf s view ne fs fd) run
""")
P("""# Lean `no_partial`: a rejected call returns 0 and leaves memory unchanged.
theorem kp_count_bad (ss ds : Nat) (s : MSt) (bad : Not (kpValid ss ds s)) : Eq Nat (kpCount ss ds s) zero :=
  bn_bit_cases (kpValidB ss ds s) (Eq Nat (kpCount ss ds s) zero)
    (fun (e : Eq Bit (kpValidB ss ds s) yes) => bad (kp_valid_b ss ds s e) (Eq Nat (kpCount ss ds s) zero))
    (fun (e : Eq Bit (kpValidB ss ds s) no) => @bn_pick_no Nat (kpValidB ss ds s) (sregs s zero) zero e)
theorem kp_count_ok (ss ds : Nat) (s : MSt) (ok : kpValid ss ds s) : Eq Nat (kpCount ss ds s) (sregs s zero) :=
  @bn_pick_yes Nat (kpValidB ss ds s) (sregs s zero) zero (kp_b_valid ss ds s ok)
theorem kp_no_partial (so sf ss dn df ds : Nat) (M : BtMem) (wf : WF b256 M) (s t : MSt) (c : Cost) (run : Steps (kpCode so sf ss dn df ds) (ofNat zero) s (ofNat (ilen (kpCode so sf ss dn df ds))) t c) (view : forall (a : Nat), Eq Nat (smem s a) (wordView M a)) (ne : Not (Eq Nat so dn)) (fs : Le (add sf ss) kp4096) (fd : Le (add df ds) kp4096) (bad : Not (kpValid ss ds s)) :
    And (Eq Nat (sregs t kc16) zero) (forall (a : Nat), Eq Nat (smem t a) (smem s a)) :=
  @eq_subst Nat zero (kpCount ss ds s) (fun (z : Nat) => kpR (kpBase so sf) (kpBase dn df) M z t -> And (Eq Nat (sregs t kc16) zero) (forall (a : Nat), Eq Nat (smem t a) (smem s a)))
    (@eq_symm Nat (kpCount ss ds s) zero (kp_count_bad ss ds s bad))
    (fun (r : kpR (kpBase so sf) (kpBase dn df) M zero t) => @and_intro (Eq Nat (sregs t kc16) zero) (forall (a : Nat), Eq Nat (smem t a) (smem s a))
      (@and_left (Eq Nat (sregs t kc16) zero) (forall (a : Nat), Eq Nat (smem t a) (wordView (kpCp (kpBase so sf) (kpBase dn df) M zero) a)) r)
      (fun (a : Nat) => @eq_trans Nat (smem t a) (wordView (kpCp (kpBase so sf) (kpBase dn df) M zero) a) (smem s a)
        (@and_right (Eq Nat (sregs t kc16) zero) (forall (a2 : Nat), Eq Nat (smem t a2) (wordView (kpCp (kpBase so sf) (kpBase dn df) M zero) a2)) r a)
        (@eq_symm Nat (smem s a) (wordView (kpCp (kpBase so sf) (kpBase dn df) M zero) a) (kp_view0 (kpBase so sf) (kpBase dn df) M (smem s) view a))))
    (@and_right (GEval (kpSafe so sf ss dn df ds s) (kpTransfer so sf ss dn df ds) s t c) (kpR (kpBase so sf) (kpBase dn df) M (kpCount ss ds s) t) (kp_contract so sf ss dn df ds M wf s t c run view ne fs fd))
# Lean `byte_result`, at the byte model: the final words are the view of the copied bytes.
# (The word-to-getB extraction of Lean `byte_of_wordView` is OPEN: no Form getB lemma yet.)
def kpOut : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> BtMem -> MSt -> BtMem := fun (so sf ss dn df ds : Nat) (M : BtMem) (s : MSt) => kpCp (kpBase so sf) (kpBase dn df) M (kpCount ss ds s)
theorem kp_byte_result (so sf ss dn df ds : Nat) (M : BtMem) (wf : WF b256 M) (s t : MSt) (c : Cost) (run : Steps (kpCode so sf ss dn df ds) (ofNat zero) s (ofNat (ilen (kpCode so sf ss dn df ds))) t c) (view : forall (a : Nat), Eq Nat (smem s a) (wordView M a)) (ne : Not (Eq Nat so dn)) (fs : Le (add sf ss) kp4096) (fd : Le (add df ds) kp4096) :
    And (WF b256 (kpOut so sf ss dn df ds M s)) (forall (a : Nat), Eq Nat (smem t a) (wordView (kpOut so sf ss dn df ds M s) a)) :=
  @and_intro (WF b256 (kpOut so sf ss dn df ds M s)) (forall (a : Nat), Eq Nat (smem t a) (wordView (kpOut so sf ss dn df ds M s) a))
    (kp_cp_wf (kpBase so sf) (kpBase dn df) M wf (kpCount ss ds s))
    (@and_right (Eq Nat (sregs t kc16) (kpCount ss ds s)) (forall (a : Nat), Eq Nat (smem t a) (wordView (kpOut so sf ss dn df ds M s) a))
      (@and_right (GEval (kpSafe so sf ss dn df ds s) (kpTransfer so sf ss dn df ds) s t c) (kpR (kpBase so sf) (kpBase dn df) M (kpCount ss ds s) t) (kp_contract so sf ss dn df ds M wf s t c run view ne fs fd)))
# Lean `delivered`.
theorem kp_delivered (so sf ss dn df ds : Nat) (M : BtMem) (s : MSt) (ok : kpValid ss ds s) (i : Nat) (hi : Lt i (sregs s zero)) :
    Eq Nat (kpOut so sf ss dn df ds M s (add (kpBase dn df) i)) (M (add (kpBase so sf) i)) :=
  kp_cp_in (kpBase so sf) (kpBase dn df) M (kpCount ss ds s) i (@eq_subst Nat (sregs s zero) (kpCount ss ds s) (fun (z : Nat) => Lt i z) (@eq_symm Nat (kpCount ss ds s) (sregs s zero) (kp_count_ok ss ds s ok)) hi)
""")
P(f"""# Lean `frame`: outside the destination grant no byte changes.
theorem kp_count_le (ss ds : Nat) (s : MSt) : Le (kpCount ss ds s) ds :=
  bn_bit_cases (kpValidB ss ds s) (Le (kpCount ss ds s) ds)
    (fun (e : Eq Bit (kpValidB ss ds s) yes) => (@eq_subst Nat (sregs s zero) (kpCount ss ds s) (fun (z : Nat) => Le z ds) (@eq_symm Nat (kpCount ss ds s) (sregs s zero) (kp_count_ok ss ds s (kp_valid_b ss ds s e))) ((fun (h : kpValid ss ds s) => {pr(VT,4,"h")}) (kp_valid_b ss ds s e))))
    (fun (e : Eq Bit (kpValidB ss ds s) no) => @eq_subst Nat zero (kpCount ss ds s) (fun (z : Nat) => Le z ds) (@eq_symm Nat (kpCount ss ds s) zero (@bn_pick_no Nat (kpValidB ss ds s) (sregs s zero) zero e)) (le_zero ds))
theorem kp_frame (so sf ss dn df ds : Nat) (M : BtMem) (s : MSt) (x : Nat) (outside : Not (And (Le (kpBase dn df) x) (Lt x (add (kpBase dn df) ds)))) :
    Eq Nat (kpOut so sf ss dn df ds M s x) (M x) :=
  kp_cp_out (kpBase so sf) (kpBase dn df) M (kpCount ss ds s) x
    (fun (h : And (Le (kpBase dn df) x) (Lt x (add (kpBase dn df) (kpCount ss ds s)))) => outside (@and_intro (Le (kpBase dn df) x) (Lt x (add (kpBase dn df) ds))
      (@and_left (Le (kpBase dn df) x) (Lt x (add (kpBase dn df) (kpCount ss ds s))) h)
      (le_trans (succ x) (add (kpBase dn df) (kpCount ss ds s)) (add (kpBase dn df) ds) (@and_right (Le (kpBase dn df) x) (Lt x (add (kpBase dn df) (kpCount ss ds s))) h)
        (add_le_add_l (kpCount ss ds s) ds (kpBase dn df) (kp_count_le ss ds s)))))
""")
P("""# Concrete instance: tenant 0 and tenant 1 eight-byte channels at offset 0 are apart.
theorem kp_apart_ex : kpApart (kpBase zero zero) eight (kpBase one zero) eight :=
  kp_apart zero zero eight one zero eight (fun (e : Eq Nat zero one) => holds_no (@eq_subst Nat zero one (fun (z : Nat) => Holds (leb z zero)) e decide)) decide decide
""")
