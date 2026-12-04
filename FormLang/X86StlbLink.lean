import FormLang.X86Plru
import FormLang.X86RestoreHw

/-!
# The per-core STLB wired into the x86 kernel

`X86Plru` treats the per-core STLB (any replacement policy `Pol`) as a standalone design.
Here it is part of the machine: the private machine `VM2` is the x86 machine of
`TenancyLinkX86` paired with the per-core STLB state `CS p`, and every user `ld`/`st`
additionally accesses the STLB set of its virtual address on the core of the running
tenant (`tacc`), paying the hit/miss cost `ev`. Tenants are scheduled on dedicated cores
(`pin` injective): the core-scheduling discipline of `X86CoreSched`, under which no flush
is needed (`Plru.pinned_NI`).

* `sim_prog2`, `frame2`: an instruction of `u` depends only on `u`'s view and `u`'s core
  slice; another tenant's program leaves both unchanged.
* `x86s_refines_kernel`: every tenant's results and full costs (x86 costs plus STLB
  hit/miss costs) on the shared machine equal its view of the kernel `kp2.Kernel`.
* `x86s_end_to_end`: hence noninterference (timing included) and cost-completeness at
  the world-switch price `swc`.

Restore puts back the tenant's core slice of the STLB with the rest of its partition
(`rmix2`); like `rmix` this is a model operation.

Shared cores: `hstepFl` flushes the entering tenant's core STLB before each operation
(public price `swFlush`), for any core assignment `pin`. `hobsFl_ni`, `x86fl_ni`:
noninterference with timing (x86 plus STLB costs) proved directly on the hardware.

Assumed, not proved, for the refinement: `pin` injective (one core per tenant; SMT siblings would share a
core slice, which leaks: `Plru.plru_smt_leaks`). Sharing cores with a flush on each
switch is NI (`x86fl_ni`) but does not refine `kp2` (the spec keeps the slice), so
cost-completeness is only transferred for dedicated cores. SMT siblings running
different tenants at the same time are not modelled here (they leak: `plru_smt_leaks`).
-/

namespace FormLang.X86.StlbLink
open FormLang FormLang.Tenancy FormLang.X86 FormLang.X86.Ni FormLang.X86.Link
  FormLang.X86.Plru
open FormLang.X86.CoreSched (SOp swFlush)

variable {Tn : Type} [DecidableEq Tn] (C : Cfg Tn) (p : Pol (Tn × Nat)) (NS : Nat)
  (pin : Tn → Nat)

/-- The STLB part of a user instruction: `ld`/`st` access the STLB of `u`'s core. -/
def tacc (u : Tn) : UInsn → MSt → CS p → CS p × Cost Res
  | .ld _ ra, s, c => ((cstep p NS false pin (.acc u (s.reg ra)) c).1,
      (cstep p NS false pin (.acc u (s.reg ra)) c).2.2)
  | .st ra _, s, c => ((cstep p NS false pin (.acc u (s.reg ra)) c).1,
      (cstep p NS false pin (.acc u (s.reg ra)) c).2.2)
  | _, _, c => (c, 0)

/-- The x86 machine with per-core STLBs, as a private machine. -/
def VM2 : Iface Res where
  Op := VOp Tn
  St := MSt × CS p
  step o x := match o with
    | .ins u i => (((ustep i (enter C u x.1)).1, (tacc p NS pin u i x.1 x.2).1),
        (ustep i (enter C u x.1)).2 + (tacc p NS pin u i x.1 x.2).2)

theorem tacc_congr (u : Tn) (i : UInsn) {s1 s2 : MSt} {c1 c2 : CS p} (hr : s1.reg = s2.reg)
    (hc : c1 (pin u) = c2 (pin u)) :
    (tacc p NS pin u i s1 c1).1 (pin u) = (tacc p NS pin u i s2 c2).1 (pin u) ∧
      (tacc p NS pin u i s1 c1).2 = (tacc p NS pin u i s2 c2).2 := by
  cases i <;> simp [tacc, cstep, cupd, hr, hc]

theorem tacc_other (hpin : Function.Injective pin) (u v : Tn) (hv : v ≠ u) (i : UInsn)
    (s : MSt) (c : CS p) : (tacc p NS pin v i s c).1 (pin u) = c (pin u) := by
  have hne : pin u ≠ pin v := fun h => hv (hpin h).symm
  cases i <;> simp [tacc, cstep, cupd, hne]

/-! ## Program simulation -/

def Rl2 (u : Tn) (x1 x2 : MSt × CS p) : Prop := Rl C u x1.1 x2.1 ∧ x1.2 (pin u) = x2.2 (pin u)

def OwnC2 (u : Tn) (c : MSt × CS p → Bool) : Prop :=
  ∀ x1 x2, Lo C u x1.1 x2.1 → x1.1.reg = x2.1.reg → x1.2 (pin u) = x2.2 (pin u) → c x1 = c x2

def Wq2 (u : Tn) : Prog (VOp Tn) (MSt × CS p) → Prop
  | .op (.ins v _) => v = u
  | .skip => True
  | .seq a b => Wq2 u a ∧ Wq2 u b
  | .ite c a b => OwnC2 C p pin u c ∧ Wq2 u a ∧ Wq2 u b
  | .rep _ a => Wq2 u a

theorem sim_ins2 (u : Tn) (i : UInsn) (x1 x2 : MSt × CS p) (hR : Rl2 C p pin u x1 x2) :
    Rl2 C p pin u ((VM2 C p NS pin).step (.ins u i) x1).1 ((VM2 C p NS pin).step (.ins u i) x2).1 ∧
      ((VM2 C p NS pin).step (.ins u i) x1).2 = ((VM2 C p NS pin).step (.ins u i) x2).2 := by
  obtain ⟨hR, hc⟩ := hR
  obtain ⟨h1, e1⟩ := sim_ins C u i x1.1 x2.1 hR
  obtain ⟨t1, t2⟩ := tacc_congr p NS pin u i hR.2.2.2.1 hc
  refine ⟨⟨h1, t1⟩, ?_⟩
  show (ustep i (enter C u x1.1)).2 + (tacc p NS pin u i x1.1 x1.2).2 =
    (ustep i (enter C u x2.1)).2 + (tacc p NS pin u i x2.1 x2.2).2
  have e1' : (ustep i (enter C u x1.1)).2 = (ustep i (enter C u x2.1)).2 := e1
  rw [e1', t2]

theorem sim_prog2 (u : Tn) : ∀ (q : Prog (VOp Tn) (MSt × CS p)), Wq2 C p pin u q → ∀ x1 x2,
    Rl2 C p pin u x1 x2 →
    Rl2 C p pin u (exec (VM2 C p NS pin).step q x1).1 (exec (VM2 C p NS pin).step q x2).1 ∧
      (exec (VM2 C p NS pin).step q x1).2 = (exec (VM2 C p NS pin).step q x2).2
  | .op (.ins v i), hw, x1, x2, hR => by
    have hv : v = u := hw
    subst hv; exact sim_ins2 C p NS pin v i x1 x2 hR
  | .skip, _, _, _, hR => ⟨hR, rfl⟩
  | .seq a b, hw, x1, x2, hR =>
    sim_seqC (Rl2 C p pin u) _ _ _ _ (sim_prog2 u a hw.1) (sim_prog2 u b hw.2) x1 x2 hR
  | .ite c a b, hw, x1, x2, hR => by
    have hc : c x1 = c x2 := hw.1 x1 x2 hR.1.2.2.1 hR.1.2.2.2.1 hR.2
    simp only [exec, hc]
    split
    · exact sim_prog2 u a hw.2.1 x1 x2 hR
    · exact sim_prog2 u b hw.2.2 x1 x2 hR
  | .rep k a, hw, x1, x2, hR => sim_iterC (Rl2 C p pin u) _ _ (sim_prog2 u a hw) k x1 x2 hR

def Fr2 (u : Tn) (x x' : MSt × CS p) : Prop :=
  Inv C x.1 → Inv C x'.1 ∧ Lo C u x'.1 x.1 ∧ x'.1.smap = x.1.smap ∧ x'.1.ac = x.1.ac ∧
    x'.2 (pin u) = x.2 (pin u)

theorem fr2_trans (u : Tn) (a b c : MSt × CS p) (h1 : Fr2 C p pin u a b) (h2 : Fr2 C p pin u b c) :
    Fr2 C p pin u a c := by
  intro hI
  obtain ⟨i1, l1, m1, a1, c1⟩ := h1 hI
  obtain ⟨i2, l2, m2, a2, c2⟩ := h2 i1
  exact ⟨i2, Lo.trans C l2 l1, m2.trans m1, a2.trans a1, c2.trans c1⟩

theorem frame2 (hpin : Function.Injective pin) (u v : Tn) (hv : v ≠ u) :
    ∀ (q : Prog (VOp Tn) (MSt × CS p)), Wq2 C p pin v q → ∀ x,
      Fr2 C p pin u x (exec (VM2 C p NS pin).step q x).1
  | .op (.ins w i), hw, x => by
    have hw : w = v := hw
    subst hw
    intro hI
    obtain ⟨i1, -, -⟩ := ustep_inv C i (s := enter C w x.1) hI rfl
    obtain ⟨-, -, -, c4, c5⟩ := ustep_ctx i (enter C w x.1)
    exact ⟨i1, ustep_other C i (s := enter C w x.1) hI rfl hv, c4, c5,
      tacc_other p NS pin hpin u w hv i x.1 x.2⟩
  | .skip, _, _ => fun hI => ⟨hI, Lo.refl C u _, rfl, rfl, rfl⟩
  | .seq a b, hw, x => pres_seqC (Fr2 C p pin u) (fr2_trans C p pin u) _ _
      (frame2 hpin u v hv a hw.1) (frame2 hpin u v hv b hw.2) x
  | .ite c a b, hw, x => by
    simp only [exec]; split
    · exact frame2 hpin u v hv a hw.2.1 x
    · exact frame2 hpin u v hv b hw.2.2 x
  | .rep k a, hw, x => pres_iterC (Fr2 C p pin u) (fun _ hI => ⟨hI, Lo.refl C u _, rfl, rfl, rfl⟩)
      (fr2_trans C p pin u) _ (frame2 hpin u v hv a hw) k x

theorem ctx_prog2 : ∀ (q : Prog (VOp Tn) (MSt × CS p)) (x : MSt × CS p),
    (exec (VM2 C p NS pin).step q x).1.1.smap = x.1.smap ∧
      (exec (VM2 C p NS pin).step q x).1.1.ac = x.1.ac
  | .op (.ins w i), x => by
    obtain ⟨-, -, -, c4, c5⟩ := ustep_ctx i (enter C w x.1); exact ⟨c4, c5⟩
  | .skip, _ => ⟨rfl, rfl⟩
  | .seq a b, x => by
    obtain ⟨a1, a2⟩ := ctx_prog2 a x
    obtain ⟨b1, b2⟩ := ctx_prog2 b (exec (VM2 C p NS pin).step a x).1
    exact ⟨b1.trans a1, b2.trans a2⟩
  | .ite c a b, x => by
    simp only [exec]; split
    · exact ctx_prog2 a x
    · exact ctx_prog2 b x
  | .rep k a, x => by
    simp only [exec]
    induction k generalizing x with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      obtain ⟨a1, a2⟩ := ctx_prog2 a x
      obtain ⟨b1, b2⟩ := ih (exec (VM2 C p NS pin).step a x).1
      exact ⟨b1.trans a1, b2.trans a2⟩

/-! ## The kernel on the shared machine with STLBs -/

def kp2 : KParams Res (VM2 C p NS pin) where
  out x := x.1.reg 0
  LOp := Tn × UInsn
  lcode l := .op (.ins l.1 l.2)
  pub _ := 0
  install _ x := x
  cShare := 0
  cSnap := cSnap
  π := swc

structure HS2 (Tn : Type) (p : Pol (Tn × Nat)) where
  m : MSt × CS p
  reg : Tn → Nat → Nat
  seed : Tn → Nat
  snaps : Tn → Nat → Option (MSt × CS p)

def sw2 (u : Tn) (h : HS2 Tn p) : MSt × CS p := ({ h.m.1 with reg := h.reg u }, h.m.2)

/-- Restore: `rmix` on the x86 state, and `u`'s core slice of the STLB. -/
def rmix2 (u : Tn) (cur sn : MSt × CS p) : MSt × CS p :=
  (rmix C u cur.1 sn.1, cupd cur.2 (pin u) (sn.2 (pin u)))

def hbody2 (u : Tn) (q : Prog (VOp Tn) (MSt × CS p)) (h : HS2 Tn p) : HS2 Tn p × Nat × Cost Res :=
  (HS2.mk (exec (VM2 C p NS pin).step q (sw2 p u h)).1
      (tupd h.reg u (exec (VM2 C p NS pin).step q (sw2 p u h)).1.1.reg) h.seed h.snaps,
    (exec (VM2 C p NS pin).step q (sw2 p u h)).1.1.reg 0,
    swc + (exec (VM2 C p NS pin).step q (sw2 p u h)).2)

def hstep2 : (kp2 C p NS pin).Op Tn → HS2 Tn p → HS2 Tn p × Nat × Cost Res
  | .lin u l, h => hbody2 C p NS pin u (.op (.ins l.1 l.2)) h
  | .side u q, h => hbody2 C p NS pin u q h
  | .share u _, h => (h, h.reg u 0, swc + 0)
  | .snap u k, h => (HS2.mk h.m h.reg h.seed (tupd h.snaps u (supd (h.snaps u) k (some (sw2 p u h)))),
      0, swc + cSnap)
  | .fork u k, h =>
    (HS2.mk h.m h.reg (tupd h.seed u (h.seed u + 1))
        (tupd h.snaps u (supd (h.snaps u) k (some (sw2 p u h)))), 0, swc + cSnap)
  | .restore u k, h => match h.snaps u k with
    | some sn =>
      (HS2.mk (rmix2 C p pin u h.m sn) (tupd h.reg u sn.1.reg) (tupd h.seed u (h.seed u + 1))
          h.snaps, 1, swc + cSnap)
    | none => (h, 0, swc + 0)

def hobs2 (u : Tn) : List ((kp2 C p NS pin).Op Tn) → HS2 Tn p → List (Nat × Cost Res)
  | [], _ => []
  | o :: t, h => (if (kp2 C p NS pin).owner o = u then [(hstep2 C p NS pin o h).2] else []) ++
      hobs2 u t (hstep2 C p NS pin o h).1

def OkOp2 : (kp2 C p NS pin).Op Tn → Prop
  | .lin u l => l.1 = u
  | .side u q => Wq2 C p pin u q
  | _ => True

def WF2 (t : List ((kp2 C p NS pin).Op Tn)) : Prop := ∀ o ∈ t, OkOp2 C p NS pin o

def SRs (u : Tn) (sm ac : Bool) : Option (MSt × CS p) → Option ((MSt × CS p) × Nat) → Prop
  | none, none => True
  | some sn, some (v, _) => Inv C sn.1 ∧ Inv C v.1 ∧ Lo C u sn.1 v.1 ∧ sn.1.reg = v.1.reg ∧
      v.1.smap = sm ∧ v.1.ac = ac ∧ sn.2 (pin u) = v.2 (pin u)
  | _, _ => False

def HG2 (sm ac : Bool) (h : HS2 Tn p) : Prop :=
  Inv C h.m.1 ∧ h.m.1.smap = sm ∧ h.m.1.ac = ac ∧ ∀ v k sn, h.snaps v k = some sn → Inv C sn.1

def Bd2 (u : Tn) (sm ac : Bool) (h : HS2 Tn p) (q : Part (MSt × CS p)) : Prop :=
  HG2 C p sm ac h ∧ Inv C q.vm.1 ∧ Lo C u h.m.1 q.vm.1 ∧ h.reg u = q.vm.1.reg ∧
    q.vm.1.smap = sm ∧ q.vm.1.ac = ac ∧ h.m.2 (pin u) = q.vm.2 (pin u) ∧
    ∀ k, SRs C p pin u sm ac (h.snaps u k) (q.snaps k)

theorem side_step2 (u : Tn) (sm ac : Bool) (q : Prog (VOp Tn) (MSt × CS p)) (hq : Wq2 C p pin u q)
    (h : HS2 Tn p) (pt : Part (MSt × CS p)) (hb : Bd2 C p pin u sm ac h pt) :
    (hbody2 C p NS pin u q h).2 = ((kp2 C p NS pin).kstep (.side u q) pt).2 ∧
      Bd2 C p pin u sm ac (hbody2 C p NS pin u q h).1 ((kp2 C p NS pin).kstep (.side u q) pt).1 := by
  obtain ⟨⟨hI, hsm, hac, hsn⟩, hIv, hL, hr, vsm, vac, hc, hS⟩ := hb
  have hR : Rl2 C p pin u (sw2 p u h) pt.vm :=
    ⟨⟨hI, hIv, hL, hr, hsm.trans vsm.symm, hac.trans vac.symm⟩, hc⟩
  obtain ⟨⟨⟨i1, i2, e3, e2, -, -⟩, ec2⟩, ec⟩ := sim_prog2 C p NS pin u q hq _ _ hR
  obtain ⟨c1, c2⟩ := ctx_prog2 C p NS pin q (sw2 p u h)
  obtain ⟨d1, d2⟩ := ctx_prog2 C p NS pin q pt.vm
  refine ⟨?_, ⟨i1, c1.trans hsm, c2.trans hac, hsn⟩, i2, e3, ?_, d1.trans vsm, d2.trans vac,
    ec2, hS⟩
  · simp only [hbody2, KParams.kstep, KParams.body, post, cost, e2, ec]; rfl
  · simp only [hbody2, tupd, if_true]; exact e2

theorem snaps_inv2 (sm ac : Bool) (u : Tn) (k : Nat) (h : HS2 Tn p) (hg : HG2 C p sm ac h) :
    ∀ v j sn, tupd h.snaps u (supd (h.snaps u) k (some (sw2 p u h))) v j = some sn → Inv C sn.1 := by
  intro v j sn hs
  unfold tupd at hs
  split at hs
  · unfold supd at hs; split at hs
    · cases hs; exact hg.1
    · exact hg.2.2.2 _ _ _ hs
  · exact hg.2.2.2 _ _ _ hs

theorem snap_sr2 (u : Tn) (sm ac : Bool) (k : Nat) (h : HS2 Tn p) (pt : Part (MSt × CS p))
    (hb : Bd2 C p pin u sm ac h pt) (x : Nat) :
    ∀ j, SRs C p pin u sm ac (tupd h.snaps u (supd (h.snaps u) k (some (sw2 p u h))) u j)
      (supd pt.snaps k (some (pt.vm, x)) j) := by
  intro j
  simp only [tupd, supd, if_true]
  split
  · exact ⟨hb.1.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩
  · exact hb.2.2.2.2.2.2.2 j

theorem step_own2 (o : (kp2 C p NS pin).Op Tn) (u : Tn) (sm ac : Bool)
    (hu : (kp2 C p NS pin).owner o = u) (ho : OkOp2 C p NS pin o) (h : HS2 Tn p)
    (pt : Part (MSt × CS p)) (hb : Bd2 C p pin u sm ac h pt) :
    (hstep2 C p NS pin o h).2 = ((kp2 C p NS pin).kstep o pt).2 ∧
      Bd2 C p pin u sm ac (hstep2 C p NS pin o h).1 ((kp2 C p NS pin).kstep o pt).1 := by
  cases o with
  | lin v l =>
    have hu : v = u := hu; subst hu
    exact side_step2 C p NS pin v sm ac (.op (.ins l.1 l.2)) ho h pt hb
  | side v q => have hu : v = u := hu; subst hu; exact side_step2 C p NS pin v sm ac q ho h pt hb
  | share v f =>
    have hu : v = u := hu; subst hu
    refine ⟨?_, hb⟩
    show (h.reg v 0, swc + 0) = (pt.vm.1.reg 0, swc + 0)
    rw [hb.2.2.2.1]
  | snap v k =>
    have hu : v = u := hu; subst hu
    obtain ⟨g, b⟩ := hb
    exact ⟨rfl, ⟨g.1, g.2.1, g.2.2.1, snaps_inv2 C p sm ac v k h g⟩, b.1, b.2.1, b.2.2.1,
      b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, snap_sr2 C p pin v sm ac k h pt ⟨g, b⟩ pt.seed⟩
  | fork v k =>
    have hu : v = u := hu; subst hu
    obtain ⟨g, b⟩ := hb
    exact ⟨rfl, ⟨g.1, g.2.1, g.2.2.1, snaps_inv2 C p sm ac v k h g⟩, b.1, b.2.1, b.2.2.1,
      b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1, snap_sr2 C p pin v sm ac k h pt ⟨g, b⟩ pt.seed⟩
  | restore v k =>
    have hu : v = u := hu; subst hu
    have hs := hb.2.2.2.2.2.2.2 k
    simp only [hstep2, KParams.kstep, KParams.body]
    cases hh : h.snaps v k with
    | none =>
      cases e : pt.snaps k with
      | none => exact ⟨rfl, hb⟩
      | some _ => rw [hh, e] at hs; exact False.elim hs
    | some sn =>
      cases e : pt.snaps k with
      | none => rw [hh, e] at hs; exact False.elim hs
      | some y =>
        obtain ⟨w, sd⟩ := y
        rw [hh, e] at hs
        obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hs
        exact ⟨rfl, ⟨rmix_inv C v hb.1.1 s1, hb.1.2.1, hb.1.2.2.1, hb.1.2.2.2⟩, s2,
          rmix_own C v s3, by simp only [tupd, if_true]; exact s4, s5, s6,
          by simp only [rmix2, cupd, if_true]; exact s7, hb.2.2.2.2.2.2.2⟩

theorem step_other2 (hpin : Function.Injective pin) (o : (kp2 C p NS pin).Op Tn) (u : Tn)
    (sm ac : Bool) (hu : (kp2 C p NS pin).owner o ≠ u) (ho : OkOp2 C p NS pin o) (h : HS2 Tn p)
    (pt : Part (MSt × CS p)) (hb : Bd2 C p pin u sm ac h pt) :
    Bd2 C p pin u sm ac (hstep2 C p NS pin o h).1 pt := by
  obtain ⟨⟨hI, hsm, hac, hsn⟩, hIv, hL, hr, vsm, vac, hc, hS⟩ := hb
  have body : ∀ (v : Tn) (q : Prog (VOp Tn) (MSt × CS p)), v ≠ u → Wq2 C p pin v q →
      Bd2 C p pin u sm ac (hbody2 C p NS pin v q h).1 pt := by
    intro v q hv hq
    obtain ⟨i1, l1, m1, a1, c1⟩ := frame2 C p NS pin hpin u v hv q hq (sw2 p v h) hI
    refine ⟨⟨i1, m1.trans hsm, a1.trans hac, hsn⟩, hIv, Lo.trans C l1 hL, ?_, vsm, vac,
      c1.trans hc, hS⟩
    simp only [hbody2, tupd, Ne.symm hv, if_false]; exact hr
  cases o with
  | lin v l => exact body v _ hu ho
  | side v q => exact body v q hu ho
  | share v f => exact ⟨⟨hI, hsm, hac, hsn⟩, hIv, hL, hr, vsm, vac, hc, hS⟩
  | snap v k =>
    have hv : u ≠ v := Ne.symm hu
    refine ⟨⟨hI, hsm, hac, snaps_inv2 C p sm ac v k h ⟨hI, hsm, hac, hsn⟩⟩, hIv, hL, hr, vsm,
      vac, hc, fun j => ?_⟩
    simp only [hstep2, tupd, hv, if_false]; exact hS j
  | fork v k =>
    have hv : u ≠ v := Ne.symm hu
    refine ⟨⟨hI, hsm, hac, snaps_inv2 C p sm ac v k h ⟨hI, hsm, hac, hsn⟩⟩, hIv, hL, hr, vsm,
      vac, hc, fun j => ?_⟩
    simp only [hstep2, tupd, hv, if_false]; exact hS j
  | restore v k =>
    have hv : u ≠ v := Ne.symm hu
    have hpv : pin u ≠ pin v := fun e => hv (hpin e)
    simp only [hstep2]
    cases hh : h.snaps v k with
    | none => exact ⟨⟨hI, hsm, hac, hsn⟩, hIv, hL, hr, vsm, vac, hc, hS⟩
    | some sn =>
      refine ⟨⟨rmix_inv C v hI (hsn v k sn hh), hsm, hac, hsn⟩, hIv,
        Lo.trans C (rmix_other C u v (Ne.symm hv) h.m.1 sn.1) hL, ?_, vsm, vac, ?_, hS⟩
      · simp only [tupd, hv, if_false]; exact hr
      · simp only [rmix2, cupd, hpv, if_false]; exact hc

theorem link2 (hpin : Function.Injective pin) (u : Tn) (sm ac : Bool) :
    ∀ (t : List ((kp2 C p NS pin).Op Tn)) (h : HS2 Tn p) (pt : Part (MSt × CS p)),
    WF2 C p NS pin t → Bd2 C p pin u sm ac h pt →
      hobs2 C p NS pin u t h = ((kp2 C p NS pin).loc Tn).lrun u t pt
  | [], _, _, _, _ => rfl
  | o :: t, h, pt, hw, hb => by
    have hw' : WF2 C p NS pin t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    simp only [hobs2, Local.lrun]
    by_cases hu : (kp2 C p NS pin).owner o = u
    · obtain ⟨e, hb'⟩ := step_own2 C p NS pin o u sm ac hu (hw o List.mem_cons_self) h pt hb
      simp only [hu, if_true, List.singleton_append, e]
      exact congrArg _ (link2 hpin u sm ac t _ _ hw' hb')
    · simp only [hu, if_false, List.nil_append]
      exact link2 hpin u sm ac t _ _ hw'
        (step_other2 C p NS pin hpin o u sm ac hu (hw o List.mem_cons_self) h pt hb)

def h02 (x : MSt × CS p) : HS2 Tn p := ⟨x, fun _ => x.1.reg, fun _ => 0, fun _ _ => none⟩

/-- **The shared x86 machine with per-core STLBs implements the kernel** (tenants on
dedicated cores): results and full costs, STLB hits/misses included, equal each tenant's
view of `kp2.Kernel`. -/
theorem x86s_refines_kernel (hpin : Function.Injective pin) (u : Tn)
    (t : List ((kp2 C p NS pin).Op Tn)) (hw : WF2 C p NS pin t) (x : MSt × CS p)
    (hI : Inv C x.1) :
    hobs2 C p NS pin u t (h02 p x) =
      view u (((kp2 C p NS pin).Kernel Tn).run t ((kp2 C p NS pin).init x)) := by
  rw [((kp2 C p NS pin).loc Tn).local_view_eq u _ ((kp2 C p NS pin).init x)]
  exact link2 C p NS pin hpin u x.1.smap x.1.ac t (h02 p x) _ hw
    ⟨⟨hI, rfl, rfl, fun _ _ _ h => nomatch h⟩, hI, Lo.refl C u x.1, rfl, rfl, rfl, rfl,
      fun _ => trivial⟩

/-- **Main theorem with STLBs**: refinement, noninterference (timing included) and
cost-completeness at the world-switch price `swc`. -/
theorem x86s_end_to_end (hpin : Function.Injective pin) (G : Grounded (VM2 C p NS pin) Tn)
    (x : MSt × CS p) (hI : Inv C x.1)
    (hG : NI .included (G.toDesign (kp2 C p NS pin).out) x) :
    (∀ u t, WF2 C p NS pin t → hobs2 C p NS pin u t (h02 p x) =
      view u (((kp2 C p NS pin).Kernel Tn).run t ((kp2 C p NS pin).init x))) ∧
    NI .included ((kp2 C p NS pin).Kernel Tn) ((kp2 C p NS pin).init x) ∧
    Provides ((kp2 C p NS pin).Kernel Tn) (G.toDesign (kp2 C p NS pin).out)
      ((kp2 C p NS pin).init x) x (kp2 C p NS pin).π :=
  ⟨fun u t hw => x86s_refines_kernel C p NS pin hpin u t hw x hI,
    (kp2 C p NS pin).secure_cost_complete .included G _ hG⟩

/-! ## Shared cores: flush on every entry

Tenants may share cores (`pin` arbitrary). The kernel flushes the entering tenant's core
STLB before each operation (`hstepFl`, public price `swFlush`). This does not refine
`kp2` (the spec keeps `u`'s slice across operations), so noninterference is proved on the
hardware directly. -/

def flh (u : Tn) (h : HS2 Tn p) : HS2 Tn p :=
  HS2.mk (h.m.1, cupd h.m.2 (pin u) (fun _ => p.empty)) h.reg h.seed h.snaps

def hstepFl (o : (kp2 C p NS pin).Op Tn) (h : HS2 Tn p) : HS2 Tn p × Nat × Cost Res :=
  ((hstep2 C p NS pin o (flh p pin ((kp2 C p NS pin).owner o) h)).1,
    (hstep2 C p NS pin o (flh p pin ((kp2 C p NS pin).owner o) h)).2.1,
    swFlush + (hstep2 C p NS pin o (flh p pin ((kp2 C p NS pin).owner o) h)).2.2)

def hobsFl (u : Tn) : List ((kp2 C p NS pin).Op Tn) → HS2 Tn p → List (Nat × Cost Res)
  | [], _ => []
  | o :: t, h => (if (kp2 C p NS pin).owner o = u then [(hstepFl C p NS pin o h).2] else []) ++
      hobsFl u t (hstepFl C p NS pin o h).1

def FrW (u : Tn) (x x' : MSt × CS p) : Prop :=
  Inv C x.1 → Inv C x'.1 ∧ Lo C u x'.1 x.1 ∧ x'.1.smap = x.1.smap ∧ x'.1.ac = x.1.ac

theorem frW (u v : Tn) (hv : v ≠ u) :
    ∀ (q : Prog (VOp Tn) (MSt × CS p)), Wq2 C p pin v q → ∀ x,
      FrW C p u x (exec (VM2 C p NS pin).step q x).1
  | .op (.ins w i), hw, x => by
    have hw : w = v := hw
    subst hw
    intro hI
    obtain ⟨i1, -, -⟩ := ustep_inv C i (s := enter C w x.1) hI rfl
    obtain ⟨-, -, -, c4, c5⟩ := ustep_ctx i (enter C w x.1)
    exact ⟨i1, ustep_other C i (s := enter C w x.1) hI rfl hv, c4, c5⟩
  | .skip, _, _ => fun hI => ⟨hI, Lo.refl C u _, rfl, rfl⟩
  | .seq a b, hw, x => pres_seqC (FrW C p u) (fun a b c h1 h2 hI => by
        obtain ⟨i1, l1, m1, a1⟩ := h1 hI
        obtain ⟨i2, l2, m2, a2⟩ := h2 i1
        exact ⟨i2, Lo.trans C l2 l1, m2.trans m1, a2.trans a1⟩) _ _
      (frW u v hv a hw.1) (frW u v hv b hw.2) x
  | .ite c a b, hw, x => by
    simp only [exec]; split
    · exact frW u v hv a hw.2.1 x
    · exact frW u v hv b hw.2.2 x
  | .rep k a, hw, x => pres_iterC (FrW C p u) (fun _ hI => ⟨hI, Lo.refl C u _, rfl, rfl⟩)
      (fun a b c h1 h2 hI => by
        obtain ⟨i1, l1, m1, a1⟩ := h1 hI
        obtain ⟨i2, l2, m2, a2⟩ := h2 i1
        exact ⟨i2, Lo.trans C l2 l1, m2.trans m1, a2.trans a1⟩) _ (frW u v hv a hw) k x

def SR3 (u : Tn) : Option (MSt × CS p) → Option (MSt × CS p) → Prop
  | none, none => True
  | some a, some b => Lo C u a.1 b.1 ∧ a.1.reg = b.1.reg
  | _, _ => False

/-- Two hardware states related for `u` (no condition on the STLBs: `u` flushes its core
on entry). -/
def B3 (u : Tn) (sm ac : Bool) (h1 h2 : HS2 Tn p) : Prop :=
  HG2 C p sm ac h1 ∧ HG2 C p sm ac h2 ∧ Lo C u h1.m.1 h2.m.1 ∧ h1.reg u = h2.reg u ∧
    ∀ k, SR3 C p u (h1.snaps u k) (h2.snaps u k)

theorem B3_flh {u : Tn} {sm ac : Bool} {h1 h2 : HS2 Tn p} (hb : B3 C p u sm ac h1 h2) :
    B3 C p u sm ac (flh p pin u h1) (flh p pin u h2) ∧
      (flh p pin u h1).m.2 (pin u) = (flh p pin u h2).m.2 (pin u) := by
  exact ⟨hb, by simp [flh, cupd]⟩

theorem stepFl_own (o : (kp2 C p NS pin).Op Tn) (u : Tn) (sm ac : Bool)
    (hu : (kp2 C p NS pin).owner o = u) (ho : OkOp2 C p NS pin o) (h1 h2 : HS2 Tn p)
    (hb : B3 C p u sm ac h1 h2) :
    (hstepFl C p NS pin o h1).2 = (hstepFl C p NS pin o h2).2 ∧
      B3 C p u sm ac (hstepFl C p NS pin o h1).1 (hstepFl C p NS pin o h2).1 := by
  simp only [hstepFl, hu]
  obtain ⟨hb, hc⟩ := B3_flh C p pin hb
  generalize flh p pin u h1 = g1 at hb hc
  generalize flh p pin u h2 = g2 at hb hc
  obtain ⟨⟨i1, m1, a1, n1⟩, ⟨i2, m2, a2, n2⟩, hL, hr, hS⟩ := hb
  have body : ∀ q : Prog (VOp Tn) (MSt × CS p), Wq2 C p pin u q →
      (hbody2 C p NS pin u q g1).2 = (hbody2 C p NS pin u q g2).2 ∧
        B3 C p u sm ac (hbody2 C p NS pin u q g1).1 (hbody2 C p NS pin u q g2).1 := by
    intro q hq
    have hR : Rl2 C p pin u (sw2 p u g1) (sw2 p u g2) :=
      ⟨⟨i1, i2, hL, hr, m1.trans m2.symm, a1.trans a2.symm⟩, hc⟩
    obtain ⟨⟨⟨j1, j2, e3, e2, -, -⟩, -⟩, ec⟩ := sim_prog2 C p NS pin u q hq _ _ hR
    obtain ⟨c1, c2⟩ := ctx_prog2 C p NS pin q (sw2 p u g1)
    obtain ⟨d1, d2⟩ := ctx_prog2 C p NS pin q (sw2 p u g2)
    refine ⟨?_, ⟨j1, c1.trans m1, c2.trans a1, n1⟩, ⟨j2, d1.trans m2, d2.trans a2, n2⟩, e3, ?_, hS⟩
    · simp only [hbody2, e2, ec]
    · simp only [hbody2, tupd, if_true]; exact e2
  cases o with
  | lin v l =>
    have hu : v = u := hu; subst hu
    obtain ⟨e, b⟩ := body (.op (.ins l.1 l.2)) ho
    exact ⟨by simp only [hstep2, e], b⟩
  | side v q =>
    have hu : v = u := hu; subst hu
    obtain ⟨e, b⟩ := body q ho
    exact ⟨by simp only [hstep2, e], b⟩
  | share v f =>
    have hu : v = u := hu; subst hu
    refine ⟨?_, ⟨i1, m1, a1, n1⟩, ⟨i2, m2, a2, n2⟩, hL, hr, hS⟩
    simp only [hstep2, hr]
  | snap v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, ⟨i1, m1, a1, snaps_inv2 C p sm ac v k g1 ⟨i1, m1, a1, n1⟩⟩,
      ⟨i2, m2, a2, snaps_inv2 C p sm ac v k g2 ⟨i2, m2, a2, n2⟩⟩, hL, hr, fun j => ?_⟩
    simp only [hstep2, tupd, supd, if_true]
    split
    · exact ⟨hL, hr⟩
    · exact hS j
  | fork v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, ⟨i1, m1, a1, snaps_inv2 C p sm ac v k g1 ⟨i1, m1, a1, n1⟩⟩,
      ⟨i2, m2, a2, snaps_inv2 C p sm ac v k g2 ⟨i2, m2, a2, n2⟩⟩, hL, hr, fun j => ?_⟩
    simp only [hstep2, tupd, supd, if_true]
    split
    · exact ⟨hL, hr⟩
    · exact hS j
  | restore v k =>
    have hu : v = u := hu; subst hu
    have hs := hS k
    simp only [hstep2]
    cases e1 : g1.snaps v k with
    | none =>
      cases e2 : g2.snaps v k with
      | none => exact ⟨rfl, ⟨i1, m1, a1, n1⟩, ⟨i2, m2, a2, n2⟩, hL, hr, hS⟩
      | some _ => rw [e1, e2] at hs; exact False.elim hs
    | some sn1 =>
      cases e2 : g2.snaps v k with
      | none => rw [e1, e2] at hs; exact False.elim hs
      | some sn2 =>
        rw [e1, e2] at hs
        refine ⟨rfl, ⟨rmix_inv C v i1 (n1 v k sn1 e1), m1, a1, n1⟩,
          ⟨rmix_inv C v i2 (n2 v k sn2 e2), m2, a2, n2⟩, ?_, ?_, hS⟩
        · exact Lo.trans C (rmix_own C v hs.1) (Lo.symm C (rmix_own C v (Lo.refl C v sn2.1)))
        · simp only [tupd, if_true]; exact hs.2

theorem stepFl_other (o : (kp2 C p NS pin).Op Tn) (u : Tn) (sm ac : Bool)
    (hu : (kp2 C p NS pin).owner o ≠ u) (ho : OkOp2 C p NS pin o) (h : HS2 Tn p)
    (hg : HG2 C p sm ac h) :
    HG2 C p sm ac (hstepFl C p NS pin o h).1 ∧ Lo C u (hstepFl C p NS pin o h).1.m.1 h.m.1 ∧
      (hstepFl C p NS pin o h).1.reg u = h.reg u ∧ (hstepFl C p NS pin o h).1.snaps u = h.snaps u := by
  simp only [hstepFl]
  have e1 : (flh p pin ((kp2 C p NS pin).owner o) h).m.1 = h.m.1 := rfl
  have e2 : (flh p pin ((kp2 C p NS pin).owner o) h).reg = h.reg := rfl
  have e3 : (flh p pin ((kp2 C p NS pin).owner o) h).snaps = h.snaps := rfl
  have hg' : HG2 C p sm ac (flh p pin ((kp2 C p NS pin).owner o) h) := hg
  rw [← e1, ← e2, ← e3]
  generalize flh p pin ((kp2 C p NS pin).owner o) h = g at hg'
  obtain ⟨hI, hsm, hac, hsn⟩ := hg'
  have body : ∀ (v : Tn) (q : Prog (VOp Tn) (MSt × CS p)), v ≠ u → Wq2 C p pin v q →
      HG2 C p sm ac (hbody2 C p NS pin v q g).1 ∧ Lo C u (hbody2 C p NS pin v q g).1.m.1 g.m.1 ∧
        (hbody2 C p NS pin v q g).1.reg u = g.reg u ∧ (hbody2 C p NS pin v q g).1.snaps u = g.snaps u := by
    intro v q hv hq
    obtain ⟨i1, l1, m1, a1⟩ := frW C p NS pin u v hv q hq (sw2 p v g) hI
    refine ⟨⟨i1, m1.trans hsm, a1.trans hac, hsn⟩, l1, ?_, rfl⟩
    simp only [hbody2, tupd, Ne.symm hv, if_false]
  cases o with
  | lin v l => exact body v _ hu ho
  | side v q => exact body v q hu ho
  | share v f => exact ⟨⟨hI, hsm, hac, hsn⟩, Lo.refl C u _, rfl, rfl⟩
  | snap v k =>
    have hv : u ≠ v := Ne.symm hu
    refine ⟨⟨hI, hsm, hac, snaps_inv2 C p sm ac v k g ⟨hI, hsm, hac, hsn⟩⟩, Lo.refl C u _, rfl, ?_⟩
    simp only [hstep2, tupd, hv, if_false]
  | fork v k =>
    have hv : u ≠ v := Ne.symm hu
    refine ⟨⟨hI, hsm, hac, snaps_inv2 C p sm ac v k g ⟨hI, hsm, hac, hsn⟩⟩, Lo.refl C u _, rfl, ?_⟩
    simp only [hstep2, tupd, hv, if_false]
  | restore v k =>
    have hv : u ≠ v := Ne.symm hu
    simp only [hstep2]
    cases hh : g.snaps v k with
    | none => exact ⟨⟨hI, hsm, hac, hsn⟩, Lo.refl C u _, rfl, rfl⟩
    | some sn =>
      refine ⟨⟨rmix_inv C v hI (hsn v k sn hh), hsm, hac, hsn⟩,
        rmix_other C u v (Ne.symm hv) g.m.1 sn.1, ?_, rfl⟩
      simp only [tupd, hv, if_false]

/-- **Shared cores with flush on entry are noninterfering**, timing (x86 and STLB costs)
included, for any replacement policy and any core assignment. -/
theorem hobsFl_ni (u : Tn) (sm ac : Bool) : ∀ (t : List ((kp2 C p NS pin).Op Tn)) (h1 h2 : HS2 Tn p),
    WF2 C p NS pin t → B3 C p u sm ac h1 h2 →
      hobsFl C p NS pin u t h1 = hobsFl C p NS pin u (t.filter fun o => (kp2 C p NS pin).owner o = u) h2
  | [], _, _, _, _ => rfl
  | o :: t, h1, h2, hw, hb => by
    have hw' : WF2 C p NS pin t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    by_cases hu : (kp2 C p NS pin).owner o = u
    · obtain ⟨e, hb'⟩ := stepFl_own C p NS pin o u sm ac hu (hw o List.mem_cons_self) h1 h2 hb
      simp only [hobsFl, List.filter_cons, hu, decide_true, if_true, List.singleton_append, e]
      exact congrArg _ (hobsFl_ni u sm ac t _ _ hw' hb')
    · simp only [hobsFl, List.filter_cons, hu, decide_false, if_false, List.nil_append,
        Bool.false_eq_true]
      obtain ⟨g, l, r, s⟩ := stepFl_other C p NS pin o u sm ac hu (hw o List.mem_cons_self) h1 hb.1
      exact hobsFl_ni u sm ac t _ _ hw' ⟨g, hb.2.1, Lo.trans C l hb.2.2.1, r.trans hb.2.2.2.1,
        fun k => by rw [s]; exact hb.2.2.2.2 k⟩

theorem x86fl_ni (u : Tn) (t : List ((kp2 C p NS pin).Op Tn)) (hw : WF2 C p NS pin t)
    (x : MSt × CS p) (hI : Inv C x.1) :
    hobsFl C p NS pin u t (h02 p x) =
      hobsFl C p NS pin u (t.filter fun o => (kp2 C p NS pin).owner o = u) (h02 p x) :=
  hobsFl_ni C p NS pin u x.1.smap x.1.ac t _ _ hw
    ⟨⟨hI, rfl, rfl, fun _ _ _ h => nomatch h⟩, ⟨hI, rfl, rfl, fun _ _ _ h => nomatch h⟩,
      Lo.refl C u x.1, rfl, fun _ => trivial⟩

end FormLang.X86.StlbLink
