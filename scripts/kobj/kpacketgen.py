#!/usr/bin/env python3
"""Generate FormLang/KPacket.form (behavioural port of FormLang/Sys/KPacket.lean)."""
import sys
PREFIX = r'''import KPacketStmt
import KObjGP
import ByteLower

# ---- Byte-memory view (Lean ByteMem `wordView`, `byte_of_wordView`, `packed`).
theorem kp_mod1 : forall (x : Nat), Eq Nat (natMod x one) zero :=
  natInd (fun (x : Nat) => Eq Nat (natMod x one) zero) (eq_refl zero)
    (fun (k : Nat) (ih : Eq Nat (natMod k one) zero) =>
      @eq_subst Nat zero (natMod k one) (fun (z : Nat) => Eq Nat (pick Nat (beq (succ z) one) zero (succ z)) zero) (@eq_symm Nat (natMod k one) zero ih) (eq_refl zero))
theorem kp_b256 : Holds (leb one b256) := decide
theorem kp_rd1 (M : BtMem) (wf : WF b256 M) (x : Nat) : Eq Nat (rdLE b256 (wBytes (swWidth b1)) M (mulR one x)) (M x) :=
  @eq_subst Nat x (mulR one x) (fun (z : Nat) => Eq Nat (rdLE b256 one M z) (M x)) (@eq_symm Nat (mulR one x) x (mr_one x))
    (md_small b256 kp_b256 (M x) (wf x))
# A byte load through a word view reads the byte.
theorem kp_ld (M : BtMem) (wf : WF b256 M) (sm : Heap) (hm : forall (a : Nat), Eq Nat (sm a) (wordView M a)) (x : Nat) :
    Eq Nat (getB (sm (natDiv x eight)) (natMod x eight) (swBytes b1)) (M x) :=
  @eq_trans Nat (getB (sm (natDiv x eight)) (natMod x eight) (swBytes b1)) (rdLE b256 (wBytes (swWidth b1)) M (mulR one x)) (M x)
    (@eq_symm Nat (rdLE b256 (wBytes (swWidth b1)) M (mulR one x)) (getB (sm (natDiv x eight)) (natMod x eight) (swBytes b1))
      (ldK b1 M sm (fun (a : Nat) => @eq_symm Nat (sm a) (wordView M a) (hm a)) x (kp_mod1 x)))
    (kp_rd1 M wf x)
# Byte windows only read the bytes they cover, so wordView respects pointwise equality.
def RdExt : Nat -> Prop := fun (k : Nat) => forall (M N : BtMem) (a : Nat), (forall (x : Nat), Eq Nat (M x) (N x)) -> Eq Nat (rdLE b256 k M a) (rdLE b256 k N a)
theorem kp_rd_ext : forall (k : Nat), RdExt k :=
  natInd RdExt (fun (M N : BtMem) (a : Nat) (h : forall (x : Nat), Eq Nat (M x) (N x)) => eq_refl zero)
    (fun (k : Nat) (ih : RdExt k) (M N : BtMem) (a : Nat) (h : forall (x : Nat), Eq Nat (M x) (N x)) =>
      @eq_subst Nat (N a) (M a) (fun (z : Nat) => Eq Nat (add (md b256 z) (mulR b256 (rdLE b256 k M (succ a)))) (add (md b256 (N a)) (mulR b256 (rdLE b256 k N (succ a)))))
        (@eq_symm Nat (M a) (N a) (h a))
        (@eq_congr Nat Nat (rdLE b256 k M (succ a)) (rdLE b256 k N (succ a)) (fun (z : Nat) => add (md b256 (N a)) (mulR b256 z)) (ih M N (succ a) h)))
theorem kp_wv_ext (M N : BtMem) (h : forall (x : Nat), Eq Nat (M x) (N x)) (a : Nat) : Eq Nat (wordView M a) (wordView N a) :=
  kp_rd_ext eight M N (mulR eight a) h
# A byte store through a word view writes the byte (v < 256).
theorem kp_wr1 (M : BtMem) (x v : Nat) (hv : Lt v b256) (y : Nat) : Eq Nat (wrLE b256 (wBytes (swWidth b1)) M (mulR one x) v y) (upd M x v y) :=
  @eq_subst Nat x (mulR one x) (fun (z : Nat) => Eq Nat (upd M z (md b256 v) y) (upd M x v y)) (@eq_symm Nat (mulR one x) x (mr_one x))
    (@eq_subst Nat v (md b256 v) (fun (z : Nat) => Eq Nat (upd M x z y) (upd M x v y)) (@eq_symm Nat (md b256 v) v (md_small b256 kp_b256 v hv)) (eq_refl (upd M x v y)))
theorem kp_st (M : BtMem) (sm : Heap) (hm : forall (a : Nat), Eq Nat (sm a) (wordView M a)) (x v : Nat) (hv : Lt v b256) (a : Nat) :
    Eq Nat (upd sm (natDiv x eight) (putB (sm (natDiv x eight)) (natMod x eight) (swBytes b1) v) a) (wordView (upd M x v) a) :=
  @eq_trans Nat (upd sm (natDiv x eight) (putB (sm (natDiv x eight)) (natMod x eight) (swBytes b1) v) a) (wordView (wrLE b256 (wBytes (swWidth b1)) M (mulR one x) v) a) (wordView (upd M x v) a)
    (@eq_symm Nat (wordView (wrLE b256 (wBytes (swWidth b1)) M (mulR one x) v) a) (upd sm (natDiv x eight) (putB (sm (natDiv x eight)) (natMod x eight) (swBytes b1) v) a)
      (stK b1 M sm (fun (q : Nat) => @eq_symm Nat (sm q) (wordView M q) (hm q)) x v (kp_mod1 x) a))
    (kp_wv_ext (wrLE b256 (wBytes (swWidth b1)) M (mulR one x) v) (upd M x v) (kp_wr1 M x v hv) a)

# ---- Lean `copied`: the first n destination bytes replaced by the source bytes.
def kpCB : Nat -> Nat -> Nat -> Bit := fun (db n x : Nat) => andB (leb db x) (leb (succ x) (add db n))
def kpCp : Nat -> Nat -> BtMem -> Nat -> BtMem := fun (sb db : Nat) (M : BtMem) (n x : Nat) =>
  pick Nat (kpCB db n x) (M (add sb (natSub x db))) (M x)
theorem kp_cp0 (sb db : Nat) (M : BtMem) (x : Nat) : Eq Nat (kpCp sb db M zero x) (M x) :=
  bn_bit_cases (leb db x) (Eq Nat (kpCp sb db M zero x) (M x))
    (fun (e : Eq Bit (leb db x) yes) => @bn_pick_no Nat (kpCB db zero x) (M (add sb (natSub x db))) (M x)
       (@andB_no_right (leb (succ x) db) (leb db x) (@bn_leb_false (succ x) db (bn_leb_add_mono db x one e))))
    (fun (e : Eq Bit (leb db x) no) => @bn_pick_no Nat (kpCB db zero x) (M (add sb (natSub x db))) (M x)
       (@andB_no_left (leb db x) (leb (succ x) db) e))
theorem kp_cp_wf (sb db : Nat) (M : BtMem) (wf : WF b256 M) (n : Nat) : WF b256 (kpCp sb db M n) :=
  fun (x : Nat) => bn_bit_cases (kpCB db n x) (Holds (leb (succ (kpCp sb db M n x)) b256))
    (fun (e : Eq Bit (kpCB db n x) yes) => @eq_subst Nat (M (add sb (natSub x db))) (kpCp sb db M n x) (fun (z : Nat) => Holds (leb (succ z) b256))
       (@eq_symm Nat (kpCp sb db M n x) (M (add sb (natSub x db))) (@bn_pick_yes Nat (kpCB db n x) (M (add sb (natSub x db))) (M x) e)) (wf (add sb (natSub x db))))
    (fun (e : Eq Bit (kpCB db n x) no) => @eq_subst Nat (M x) (kpCp sb db M n x) (fun (z : Nat) => Holds (leb (succ z) b256))
       (@eq_symm Nat (kpCp sb db M n x) (M x) (@bn_pick_no Nat (kpCB db n x) (M (add sb (natSub x db))) (M x) e)) (wf x))
# Outside the written prefix, copied is the original byte.
theorem kp_cp_out (sb db : Nat) (M : BtMem) (n x : Nat) (out : Not (And (Le db x) (Lt x (add db n)))) : Eq Nat (kpCp sb db M n x) (M x) :=
  bn_bit_cases (kpCB db n x) (Eq Nat (kpCp sb db M n x) (M x))
    (fun (e : Eq Bit (kpCB db n x) yes) => out (@and_intro (Le db x) (Lt x (add db n)) (andB_left (leb db x) (leb (succ x) (add db n)) e) (andB_right (leb db x) (leb (succ x) (add db n)) e)) (Eq Nat (kpCp sb db M n x) (M x)))
    (fun (e : Eq Bit (kpCB db n x) no) => @bn_pick_no Nat (kpCB db n x) (M (add sb (natSub x db))) (M x) e)
theorem kp_cp_in (sb db : Nat) (M : BtMem) (n i : Nat) (hi : Lt i n) : Eq Nat (kpCp sb db M n (add db i)) (M (add sb i)) :=
  @eq_trans Nat (kpCp sb db M n (add db i)) (M (add sb (natSub (add db i) db))) (M (add sb i))
    (@bn_pick_yes Nat (kpCB db n (add db i)) (M (add sb (natSub (add db i) db))) (M (add db i))
      (@andB_yes (leb db (add db i)) (leb (succ (add db i)) (add db n)) (bn_leb_add db i) (bn_leb_add_mono_left db (succ i) n hi)))
    (@eq_congr Nat Nat (natSub (add db i) db) i (fun (z : Nat) => M (add sb z))
      (@eq_trans Nat (natSub (add db i) db) (natSub (add i db) db) i (@eq_congr Nat Nat (add db i) (add i db) (fun (z : Nat) => natSub z db) (add_comm db i)) (add_sub_cancel i db)))
# One more byte (Lean `nextByte`, memory half), given the source byte is not yet overwritten.
theorem kp_next (sb db : Nat) (M : BtMem) (i : Nat) (fresh : Eq Nat (kpCp sb db M i (add sb i)) (M (add sb i))) (x : Nat) :
    Eq Nat (upd (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i)) x) (kpCp sb db M (succ i) x) :=
  bn_eq_or_ne (add db i) x (Eq Nat (upd (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i)) x) (kpCp sb db M (succ i) x))
    (fun (e : Eq Nat (add db i) x) => @eq_subst Nat (add db i) x (fun (z : Nat) => Eq Nat (upd (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i)) z) (kpCp sb db M (succ i) z)) e
      (@eq_trans Nat (upd (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i)) (add db i)) (M (add sb i)) (kpCp sb db M (succ i) (add db i))
        (@eq_trans Nat (upd (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i)) (add db i)) (kpCp sb db M i (add sb i)) (M (add sb i))
          (bn_upd_hit (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i))) fresh)
        (@eq_symm Nat (kpCp sb db M (succ i) (add db i)) (M (add sb i)) (kp_cp_in sb db M (succ i) i (bn_leb_refl (succ i))))))
    (fun (ne : Eq Nat (add db i) x -> Falsity) =>
      @eq_trans Nat (upd (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i)) x) (kpCp sb db M i x) (kpCp sb db M (succ i) x)
        (bn_upd_miss (kpCp sb db M i) (add db i) (kpCp sb db M i (add sb i)) x ne)
        (@eq_subst Bit (leb x (add db i)) (leb (succ x) (add db i))
          (fun (z : Bit) => Eq Nat (pick Nat (andB (leb db x) z) (M (add sb (natSub x db))) (M x)) (kpCp sb db M (succ i) x))
          (@eq_symm Bit (leb (succ x) (add db i)) (leb x (add db i)) (bn_leb_succ_ne x (add db i) (fun (e : Eq Nat x (add db i)) => ne (@eq_symm Nat x (add db i) e))))
          (eq_refl (kpCp sb db M (succ i) x))))
'''
def AND(ts): return ts[0] if len(ts)==1 else f"(And {ts[0]} {AND(ts[1:])})"
def mk(ts, ps): return ps[0] if len(ts)==1 else f"(@and_intro {ts[0]} {AND(ts[1:])} {ps[0]} {mk(ts[1:],ps[1:])})"
def pr(ts, j, h):
    """project component j of AND(ts) from proof h."""
    if len(ts)==1: return h
    if j==0: return f"(@and_left {ts[0]} {AND(ts[1:])} {h})"
    return pr(ts[1:], j-1, f"(@and_right {ts[0]} {AND(ts[1:])} {h})")
o=[PREFIX]; P=o.append
exec(open(__file__.replace("kpacketgen.py","kpacketbody.py")).read())
open(sys.argv[1],"w").write("\n".join(o))
