import FormLang.X86Ni
import FormLang.Tenancy

/-!
# The whole two-tier kernel on the x86 model

`TenancyLink2` implements every kernel operation on the abstract shared `SetHw`
hardware. Here the hardware is the x86 model itself (`X86`, `X86Ni`): one machine
state (memory with every tenant's 4-level page tables, PCID-tagged TLB,
paging-structure caches, physically indexed data cache), shared by all tenants, with
world switches that do **not** flush anything.

* The private machine `VM` is the x86 machine run by one tenant: an operation
  `.ins u i` enters `u`'s context (CR3 with `u`'s PCID and root, CPL 3, `u`'s PKRU) and
  runs user instruction `i` (`Ni.ustep`).
* Linux tier: one instruction; side door: arbitrary programs (sequencing, branches on
  the tenant's own view, bounded loops).
* `snap`/`fork` save the machine state (with the tenant's registers); `restore` writes
  back the tenant's memory, the TLB and paging-structure-cache slices under its PCID,
  and the data-cache sets of its color, and its registers (`rmix`).

`x86_refines_kernel`: every tenant's observations (results and full x86 costs) of the
shared hardware equal its view of `kp.Kernel`, for well-formed traces whose start
state satisfies the isolation invariant `Inv`. `x86_end_to_end` then transfers
noninterference and cost-completeness at price `swc`.

Assumed, not proved: restoring a TLB/paging-structure-cache slice is a model
operation (real x86 cannot load TLB entries; a kernel would flush the PCID, which this
equality does not cover).
-/

namespace FormLang.X86.Link
open FormLang FormLang.Tenancy FormLang.X86 FormLang.X86.Ni

variable {Tn : Type} (C : Cfg Tn)

/-- Enter tenant `u`'s context: CR3 (PCID, root, no flush), CPL 3, PKRU. -/
def enter (u : Tn) (s : MSt) : MSt := { s with cr3 := C.cr3 u, cpl := 3, pkru := C.pk u }

inductive VOp (Tn : Type) | ins (u : Tn) (i : UInsn)

/-- The x86 machine as a private machine. -/
def VM : Iface Res where
  Op := VOp Tn
  St := MSt
  step o s := match o with
    | .ins u i => ustep i (enter C u s)

/-- World-switch price: CR3 write without flush, register restore, PKRU write. -/
def swc : Cost Res := cv 3 0 0 0 0 0 0 0
def cSnap : Cost Res := cv 1 0 0 0 0 0 0 0

def kp : KParams Res (VM C) where
  out s := s.reg 0
  LOp := Tn × UInsn
  lcode l := .op (.ins l.1 l.2)
  pub _ := 0
  install _ s := s
  cShare := 0
  cSnap := cSnap
  π := swc

variable [DecidableEq Tn]

structure HS (Tn : Type) where
  m : MSt
  reg : Tn → Nat → Nat
  seed : Tn → Nat
  snaps : Tn → Nat → Option MSt

def tupd {α : Type} (f : Tn → α) (u : Tn) (x : α) : Tn → α := fun v => if v = u then x else f v

/-- Switch the shared machine to `u`'s registers. -/
def sw (u : Tn) (h : HS Tn) : MSt := { h.m with reg := h.reg u }

/-- Restore `u`'s partition of the machine from snapshot `sn`: its memory, its TLB and
paging-structure-cache slices, and the data-cache sets of its color (set `i` has the
color of address `8 i`). -/
def rmix (u : Tn) (cur sn : MSt) : MSt :=
  { cur with mem := fun a => if C.own a = u then sn.mem a else cur.mem a, tlb := fun q => if q = P C u then sn.tlb q else cur.tlb q, psc := fun q => if q = P C u then sn.psc q else cur.psc q, dc := fun i => if i < 4096 ∧ C.own (8 * i) = u then sn.dc i else cur.dc i }

def hbody (u : Tn) (q : Prog (VOp Tn) MSt) (h : HS Tn) : HS Tn × Nat × Cost Res :=
  ({ h with m := (exec (VM C).step q (sw u h)).1, reg := tupd h.reg u (exec (VM C).step q (sw u h)).1.reg },
    (exec (VM C).step q (sw u h)).1.reg 0, swc + (exec (VM C).step q (sw u h)).2)

/-- The kernel on the shared x86 machine. -/
def hstep : (kp C).Op Tn → HS Tn → HS Tn × Nat × Cost Res
  | .lin u l, h => hbody C u (.op (.ins l.1 l.2)) h
  | .side u q, h => hbody C u q h
  | .share u _, h => (h, h.reg u 0, swc + 0)
  | .snap u k, h => ({ h with snaps := tupd h.snaps u (supd (h.snaps u) k (some (sw u h))) }, 0,
      swc + cSnap)
  | .fork u k, h =>
    ({ h with snaps := tupd h.snaps u (supd (h.snaps u) k (some (sw u h))), seed := tupd h.seed u (h.seed u + 1) },
      0, swc + cSnap)
  | .restore u k, h => match h.snaps u k with
    | some sn =>
      ({ h with m := rmix C u h.m sn, reg := tupd h.reg u sn.reg, seed := tupd h.seed u (h.seed u + 1) },
        1, swc + cSnap)
    | none => (h, 0, swc + 0)

def hobs (u : Tn) : List ((kp C).Op Tn) → HS Tn → List (Nat × Cost Res)
  | [], _ => []
  | o :: t, h => (if (kp C).owner o = u then [(hstep C o h).2] else []) ++
      hobs u t (hstep C o h).1

/-! ## Well-formedness -/

/-- A branch condition reads only `u`'s view and registers. -/
def OwnC (u : Tn) (c : MSt → Bool) : Prop :=
  ∀ s1 s2, Lo C u s1 s2 → s1.reg = s2.reg → c s1 = c s2

def Wq (u : Tn) : Prog (VOp Tn) MSt → Prop
  | .op (.ins v _) => v = u
  | .skip => True
  | .seq p q => Wq u p ∧ Wq u q
  | .ite c p q => OwnC C u c ∧ Wq u p ∧ Wq u q
  | .rep _ p => Wq u p

def OkOp : (kp C).Op Tn → Prop
  | .lin u l => l.1 = u
  | .side u q => Wq C u q
  | _ => True

def WF (t : List ((kp C).Op Tn)) : Prop := ∀ o ∈ t, OkOp C o

/-! ## Generic simulation -/

section Gen
variable {A B : Type}

theorem sim_seqC (Rl : A → B → Prop) (f g : A → A × Cost Res) (f' g' : B → B × Cost Res)
    (hf : ∀ a b, Rl a b → Rl (f a).1 (f' b).1 ∧ (f a).2 = (f' b).2)
    (hg : ∀ a b, Rl a b → Rl (g a).1 (g' b).1 ∧ (g a).2 = (g' b).2) :
    ∀ a b, Rl a b → Rl (seqC f g a).1 (seqC f' g' b).1 ∧ (seqC f g a).2 = (seqC f' g' b).2 := by
  intro a b h
  obtain ⟨h1, e1⟩ := hf a b h
  obtain ⟨h2, e2⟩ := hg _ _ h1
  exact ⟨h2, by simp only [seqC, e1, e2]⟩

theorem sim_iterC (Rl : A → B → Prop) (f : A → A × Cost Res) (f' : B → B × Cost Res)
    (hf : ∀ a b, Rl a b → Rl (f a).1 (f' b).1 ∧ (f a).2 = (f' b).2) :
    ∀ k a b, Rl a b → Rl (iterC f k a).1 (iterC f' k b).1 ∧ (iterC f k a).2 = (iterC f' k b).2
  | 0, _, _, h => ⟨h, rfl⟩
  | k + 1, a, b, h => sim_seqC Rl f _ f' _ hf (sim_iterC Rl f f' hf k) a b h

theorem pres_seqC (P : A → A → Prop) (htr : ∀ a b c, P a b → P b c → P a c)
    (f g : A → A × Cost Res) (hf : ∀ a, P a (f a).1) (hg : ∀ a, P a (g a).1) :
    ∀ a, P a (seqC f g a).1 := fun a => htr _ _ _ (hf a) (hg _)

theorem pres_iterC (P : A → A → Prop) (hrf : ∀ a, P a a) (htr : ∀ a b c, P a b → P b c → P a c)
    (f : A → A × Cost Res) (hf : ∀ a, P a (f a).1) : ∀ k a, P a (iterC f k a).1
  | 0, a => hrf a
  | k + 1, a => pres_seqC P htr f _ hf (pres_iterC P hrf htr f hf k) a

end Gen

/-! ## Program simulation -/

/-- Shared machine and private machine agree on `u`'s view, registers and the
SMAP/AC context, and both satisfy the isolation invariant. -/
def Rl (u : Tn) (s1 s2 : MSt) : Prop :=
  Inv C s1 ∧ Inv C s2 ∧ Lo C u s1 s2 ∧ s1.reg = s2.reg ∧ s1.smap = s2.smap ∧ s1.ac = s2.ac

theorem sim_ins (u : Tn) (i : UInsn) (s1 s2 : MSt) (hR : Rl C u s1 s2) :
    Rl C u ((VM C).step (.ins u i) s1).1 ((VM C).step (.ins u i) s2).1 ∧
      ((VM C).step (.ins u i) s1).2 = ((VM C).step (.ins u i) s2).2 := by
  obtain ⟨hI1, hI2, hL, hr, hsm, hac⟩ := hR
  have hal : allowed (enter C u s1) = allowed (enter C u s2) := allowed_congr rfl hsm hac rfl
  obtain ⟨e1, e2, e3⟩ := ustep_congr C i (s1 := enter C u s1) (s2 := enter C u s2)
    hI1 hI2 rfl rfl hr hal hL
  obtain ⟨i1, -, -⟩ := ustep_inv C i (s := enter C u s1) hI1 rfl
  obtain ⟨i2, -, -⟩ := ustep_inv C i (s := enter C u s2) hI2 rfl
  obtain ⟨-, -, -, c4, c5⟩ := ustep_ctx i (enter C u s1)
  obtain ⟨-, -, -, d4, d5⟩ := ustep_ctx i (enter C u s2)
  exact ⟨⟨i1, i2, e3, e2, c4.trans (hsm.trans d4.symm), c5.trans (hac.trans d5.symm)⟩, e1⟩

theorem sim_prog (u : Tn) : ∀ (q : Prog (VOp Tn) MSt), Wq C u q → ∀ s1 s2, Rl C u s1 s2 →
    Rl C u (exec (VM C).step q s1).1 (exec (VM C).step q s2).1 ∧
      (exec (VM C).step q s1).2 = (exec (VM C).step q s2).2
  | .op (.ins v i), hw, s1, s2, hR => by
    have hv : v = u := hw
    subst hv; exact sim_ins C v i s1 s2 hR
  | .skip, _, _, _, hR => ⟨hR, rfl⟩
  | .seq p q, hw, s1, s2, hR =>
    sim_seqC (Rl C u) _ _ _ _ (sim_prog u p hw.1) (sim_prog u q hw.2) s1 s2 hR
  | .ite c p q, hw, s1, s2, hR => by
    have hc : c s1 = c s2 := hw.1 s1 s2 hR.2.2.1 hR.2.2.2.1
    simp only [exec, hc]
    split
    · exact sim_prog u p hw.2.1 s1 s2 hR
    · exact sim_prog u q hw.2.2 s1 s2 hR
  | .rep k p, hw, s1, s2, hR => sim_iterC (Rl C u) _ _ (sim_prog u p hw) k s1 s2 hR

/-- Another tenant's program keeps the invariant and the context, and leaves `u`'s view
unchanged. -/
def Fr (u : Tn) (s s' : MSt) : Prop :=
  Inv C s → Inv C s' ∧ Lo C u s' s ∧ s'.smap = s.smap ∧ s'.ac = s.ac

theorem fr_trans (u : Tn) (a b c : MSt) (h1 : Fr C u a b) (h2 : Fr C u b c) : Fr C u a c := by
  intro hI
  obtain ⟨i1, l1, m1, a1⟩ := h1 hI
  obtain ⟨i2, l2, m2, a2⟩ := h2 i1
  exact ⟨i2, Lo.trans C l2 l1, m2.trans m1, a2.trans a1⟩

theorem frame (u v : Tn) (hv : v ≠ u) : ∀ (q : Prog (VOp Tn) MSt), Wq C v q → ∀ s,
    Fr C u s (exec (VM C).step q s).1
  | .op (.ins w i), hw, s => by
    have hw : w = v := hw
    subst hw
    intro hI
    obtain ⟨i1, -, -⟩ := ustep_inv C i (s := enter C w s) hI rfl
    obtain ⟨-, -, -, c4, c5⟩ := ustep_ctx i (enter C w s)
    exact ⟨i1, ustep_other C i (s := enter C w s) hI rfl hv, c4, c5⟩
  | .skip, _, _ => fun hI => ⟨hI, Lo.refl C u _, rfl, rfl⟩
  | .seq p q, hw, s => pres_seqC (Fr C u) (fr_trans C u) _ _ (frame u v hv p hw.1)
      (frame u v hv q hw.2) s
  | .ite c p q, hw, s => by
    simp only [exec]; split
    · exact frame u v hv p hw.2.1 s
    · exact frame u v hv q hw.2.2 s
  | .rep k p, hw, s => pres_iterC (Fr C u) (fun _ hI => ⟨hI, Lo.refl C u _, rfl, rfl⟩)
      (fr_trans C u) _ (frame u v hv p hw) k s

/-! ## Restore -/

theorem cset_lt (a : Nat) : cset a < 4096 := Nat.mod_lt _ (by decide)

theorem cset_rep {i : Nat} (hi : i < 4096) : cset (8 * i) = i := by
  simp only [cset]; rw [Nat.mul_div_cancel_left _ (by decide)]; exact Nat.mod_eq_of_lt hi

theorem rmix_inv (u : Tn) {cur sn : MSt} (h1 : Inv C cur) (h2 : Inv C sn) :
    Inv C (rmix C u cur sn) := by
  refine ⟨fun a ha => ?_, fun x => ?_, fun w x e he => ?_, fun w k key r hr => ?_⟩
  · simp only [rmix]; split
    · exact h2.1 a ha
    · exact h1.1 a ha
  · simp only [rmix]; split
    · exact h2.2.1 x
    · exact h1.2.1 x
  · simp only [rmix] at he; split at he
    · exact h2.2.2.1 w x e he
    · exact h1.2.2.1 w x e he
  · simp only [rmix] at hr; split at hr
    · exact h2.2.2.2 w k key r hr
    · exact h1.2.2.2 w k key r hr

theorem rmix_own (u : Tn) {cur sn v : MSt} (h : Lo C u sn v) : Lo C u (rmix C u cur sn) v := by
  refine ⟨fun a ha => ?_, ?_, ?_, fun a ha => ?_⟩
  · simp only [rmix, ha, if_true]; exact h.1 a ha
  · simp only [rmix, if_true]; exact h.2.1
  · simp only [rmix, if_true]; exact h.2.2.1
  · have hl := cset_lt a
    have ho : C.own (8 * cset a) = u := by
      rw [← ha]; exact C.colored _ _ (cset_rep hl)
    simp only [rmix, hl, ho, and_self, if_true]; exact h.2.2.2 a ha

theorem rmix_other (u v : Tn) (hv : v ≠ u) (cur sn : MSt) : Lo C u (rmix C v cur sn) cur := by
  have hq : P C u ≠ P C v := fun h => hv (C.pcid_inj u v h).symm
  refine ⟨fun a ha => ?_, ?_, ?_, fun a ha => ?_⟩
  · have : C.own a ≠ v := by rw [ha]; exact Ne.symm hv
    simp only [rmix, this, if_false]
  · simp only [rmix, hq, if_false]
  · simp only [rmix, hq, if_false]
  · have ho : C.own (8 * cset a) ≠ v := by
      rw [C.colored _ _ (cset_rep (cset_lt a)), ha]; exact Ne.symm hv
    simp only [rmix, ho, and_false, if_false]

/-! ## The kernel step on the shared machine -/

/-- Snapshot tables agree on `u`'s view and registers; both satisfy the invariant. -/
def SR (u : Tn) (sm ac : Bool) : Option MSt → Option (MSt × Nat) → Prop
  | none, none => True
  | some sn, some (v, _) => Inv C sn ∧ Inv C v ∧ Lo C u sn v ∧ sn.reg = v.reg ∧
      v.smap = sm ∧ v.ac = ac
  | _, _ => False

/-- Global hardware invariant: isolation invariant on the live state and every snapshot,
fixed SMAP/AC. -/
def HG (sm ac : Bool) (h : HS Tn) : Prop :=
  Inv C h.m ∧ h.m.smap = sm ∧ h.m.ac = ac ∧ ∀ v k sn, h.snaps v k = some sn → Inv C sn

/-- Between operations, for tenant `u`. -/
def Bd (u : Tn) (sm ac : Bool) (h : HS Tn) (p : Part MSt) : Prop :=
  HG C sm ac h ∧ Inv C p.vm ∧ Lo C u h.m p.vm ∧ h.reg u = p.vm.reg ∧ p.vm.smap = sm ∧
    p.vm.ac = ac ∧ ∀ k, SR C u sm ac (h.snaps u k) (p.snaps k)

theorem ctx_prog : ∀ (q : Prog (VOp Tn) MSt) (s : MSt),
    (exec (VM C).step q s).1.smap = s.smap ∧ (exec (VM C).step q s).1.ac = s.ac
  | .op (.ins w i), s => by
    obtain ⟨-, -, -, c4, c5⟩ := ustep_ctx i (enter C w s); exact ⟨c4, c5⟩
  | .skip, _ => ⟨rfl, rfl⟩
  | .seq p q, s => by
    obtain ⟨a1, a2⟩ := ctx_prog p s
    obtain ⟨b1, b2⟩ := ctx_prog q (exec (VM C).step p s).1
    exact ⟨b1.trans a1, b2.trans a2⟩
  | .ite c p q, s => by
    simp only [exec]; split
    · exact ctx_prog p s
    · exact ctx_prog q s
  | .rep k p, s => by
    simp only [exec]
    induction k generalizing s with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      obtain ⟨a1, a2⟩ := ctx_prog p s
      obtain ⟨b1, b2⟩ := ih (exec (VM C).step p s).1
      exact ⟨b1.trans a1, b2.trans a2⟩

theorem side_step (u : Tn) (sm ac : Bool) (q : Prog (VOp Tn) MSt) (hq : Wq C u q) (h : HS Tn)
    (p : Part MSt) (hb : Bd C u sm ac h p) :
    (hbody C u q h).2 = ((kp C).kstep (.side u q) p).2 ∧
      Bd C u sm ac (hbody C u q h).1 ((kp C).kstep (.side u q) p).1 := by
  obtain ⟨⟨hI, hsm, hac, hsn⟩, hIv, hL, hr, vsm, vac, hS⟩ := hb
  have hR : Rl C u (sw u h) p.vm := ⟨hI, hIv, hL, hr, hsm.trans vsm.symm, hac.trans vac.symm⟩
  obtain ⟨⟨i1, i2, e3, e2, -, -⟩, ec⟩ := sim_prog C u q hq _ _ hR
  obtain ⟨c1, c2⟩ := ctx_prog C q (sw u h)
  obtain ⟨d1, d2⟩ := ctx_prog C q p.vm
  refine ⟨?_, ⟨i1, c1.trans hsm, c2.trans hac, hsn⟩, i2, e3, ?_, d1.trans vsm, d2.trans vac, hS⟩
  · simp only [hbody, KParams.kstep, KParams.body, post, cost, e2, ec]; rfl
  · simp only [hbody, tupd, if_true]; exact e2

theorem snaps_inv (sm ac : Bool) (u : Tn) (k : Nat) (h : HS Tn) (hg : HG C sm ac h) :
    ∀ v j sn, tupd h.snaps u (supd (h.snaps u) k (some (sw u h))) v j = some sn → Inv C sn := by
  intro v j sn hs
  unfold tupd at hs
  split at hs
  · unfold supd at hs; split at hs
    · cases hs; exact hg.1
    · exact hg.2.2.2 _ _ _ hs
  · exact hg.2.2.2 _ _ _ hs

theorem snap_sr (u : Tn) (sm ac : Bool) (k : Nat) (h : HS Tn) (p : Part MSt) (hb : Bd C u sm ac h p)
    (x : Nat) : ∀ j, SR C u sm ac (tupd h.snaps u (supd (h.snaps u) k (some (sw u h))) u j)
      (supd p.snaps k (some (p.vm, x)) j) := by
  intro j
  simp only [tupd, supd, if_true]
  split
  · exact ⟨hb.1.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
  · exact hb.2.2.2.2.2.2 j

theorem step_own (o : (kp C).Op Tn) (u : Tn) (sm ac : Bool) (hu : (kp C).owner o = u)
    (ho : OkOp C o) (h : HS Tn) (p : Part MSt) (hb : Bd C u sm ac h p) :
    (hstep C o h).2 = ((kp C).kstep o p).2 ∧ Bd C u sm ac (hstep C o h).1 ((kp C).kstep o p).1 := by
  cases o with
  | lin v l =>
    have hu : v = u := hu; subst hu
    exact side_step C v sm ac (.op (.ins l.1 l.2)) ho h p hb
  | side v q => have hu : v = u := hu; subst hu; exact side_step C v sm ac q ho h p hb
  | share v f =>
    have hu : v = u := hu; subst hu
    refine ⟨?_, hb⟩
    show (h.reg v 0, swc + 0) = (p.vm.reg 0, swc + 0)
    rw [hb.2.2.2.1]
  | snap v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, ⟨hb.1.1, hb.1.2.1, hb.1.2.2.1, snaps_inv C sm ac v k h hb.1⟩, hb.2.1, hb.2.2.1,
      hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, snap_sr C v sm ac k h p hb p.seed⟩
  | fork v k =>
    have hu : v = u := hu; subst hu
    refine ⟨rfl, ⟨hb.1.1, hb.1.2.1, hb.1.2.2.1, snaps_inv C sm ac v k h hb.1⟩, hb.2.1, hb.2.2.1,
      hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, snap_sr C v sm ac k h p hb p.seed⟩
  | restore v k =>
    have hu : v = u := hu; subst hu
    have hs := hb.2.2.2.2.2.2 k
    simp only [hstep, KParams.kstep, KParams.body]
    cases hh : h.snaps v k with
    | none =>
      cases e : p.snaps k with
      | none => exact ⟨rfl, hb⟩
      | some _ => rw [hh, e] at hs; exact False.elim hs
    | some sn =>
      cases e : p.snaps k with
      | none => rw [hh, e] at hs; exact False.elim hs
      | some y =>
        obtain ⟨w, sd⟩ := y
        rw [hh, e] at hs
        obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
        exact ⟨rfl, ⟨rmix_inv C v hb.1.1 s1, hb.1.2.1, hb.1.2.2.1, hb.1.2.2.2⟩, s2,
          rmix_own C v s3, by simp only [tupd, if_true]; exact s4, s5, s6, hb.2.2.2.2.2.2⟩

theorem step_other (o : (kp C).Op Tn) (u : Tn) (sm ac : Bool) (hu : (kp C).owner o ≠ u)
    (ho : OkOp C o) (h : HS Tn) (p : Part MSt) (hb : Bd C u sm ac h p) :
    Bd C u sm ac (hstep C o h).1 p := by
  obtain ⟨⟨hI, hsm, hac, hsn⟩, hIv, hL, hr, vsm, vac, hS⟩ := hb
  have body : ∀ (v : Tn) (q : Prog (VOp Tn) MSt), v ≠ u → Wq C v q →
      Bd C u sm ac (hbody C v q h).1 p := by
    intro v q hv hq
    obtain ⟨i1, l1, m1, a1⟩ := frame C u v hv q hq (sw v h) hI
    refine ⟨⟨i1, m1.trans hsm, a1.trans hac, hsn⟩, hIv, Lo.trans C l1 hL, ?_, vsm, vac, hS⟩
    simp only [hbody, tupd, Ne.symm hv, if_false]; exact hr
  cases o with
  | lin v l => exact body v _ hu ho
  | side v q => exact body v q hu ho
  | share v f => exact ⟨⟨hI, hsm, hac, hsn⟩, hIv, hL, hr, vsm, vac, hS⟩
  | snap v k =>
    have hv : u ≠ v := Ne.symm hu
    refine ⟨⟨hI, hsm, hac, snaps_inv C sm ac v k h ⟨hI, hsm, hac, hsn⟩⟩, hIv, hL, hr, vsm, vac,
      fun j => ?_⟩
    simp only [hstep, tupd, hv, if_false]; exact hS j
  | fork v k =>
    have hv : u ≠ v := Ne.symm hu
    refine ⟨⟨hI, hsm, hac, snaps_inv C sm ac v k h ⟨hI, hsm, hac, hsn⟩⟩, hIv, hL, ?_, vsm, vac,
      fun j => ?_⟩
    · simp only [hstep, tupd, hv, if_false]; exact hr
    · simp only [hstep, tupd, hv, if_false]; exact hS j
  | restore v k =>
    have hv : u ≠ v := Ne.symm hu
    simp only [hstep]
    cases hh : h.snaps v k with
    | none => exact ⟨⟨hI, hsm, hac, hsn⟩, hIv, hL, hr, vsm, vac, hS⟩
    | some sn =>
      refine ⟨⟨rmix_inv C v hI (hsn v k sn hh), hsm, hac, hsn⟩, hIv,
        Lo.trans C (rmix_other C u v (Ne.symm hv) h.m sn) hL, ?_, vsm, vac, hS⟩
      simp only [tupd, hv, if_false]; exact hr

theorem link (u : Tn) (sm ac : Bool) : ∀ (t : List ((kp C).Op Tn)) (h : HS Tn) (p : Part MSt),
    WF C t → Bd C u sm ac h p → hobs C u t h = ((kp C).loc Tn).lrun u t p
  | [], _, _, _, _ => rfl
  | o :: t, h, p, hw, hb => by
    have hw' : WF C t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    simp only [hobs, Local.lrun]
    by_cases hu : (kp C).owner o = u
    · obtain ⟨e, hb'⟩ := step_own C o u sm ac hu (hw o List.mem_cons_self) h p hb
      simp only [hu, if_true, List.singleton_append, e]
      exact congrArg _ (link u sm ac t _ _ hw' hb')
    · simp only [hu, if_false, List.nil_append]
      exact link u sm ac t _ _ hw' (step_other C o u sm ac hu (hw o List.mem_cons_self) h p hb)

/-- Initial hardware state: the start machine, every tenant with its registers, no
snapshots. -/
def h0 (s : MSt) : HS Tn := ⟨s, fun _ => s.reg, fun _ => 0, fun _ _ => none⟩

/-- **The shared x86 machine implements the whole kernel.** Linux tier, side-door
programs, snapshots, forks, restores and sharing, all on one x86 machine with
PCID-tagged TLB, paging-structure caches and a colored data cache, without flushes:
every tenant's results and full x86 costs equal its view of the kernel. -/
theorem x86_refines_kernel (u : Tn) (t : List ((kp C).Op Tn)) (hw : WF C t) (s : MSt)
    (hI : Inv C s) :
    hobs C u t (h0 s) = view u (((kp C).Kernel Tn).run t ((kp C).init s)) := by
  rw [((kp C).loc Tn).local_view_eq u _ ((kp C).init s)]
  exact link C u s.smap s.ac t (h0 s) _ hw
    ⟨⟨hI, rfl, rfl, fun _ _ _ h => nomatch h⟩, hI, Lo.refl C u s, rfl, rfl, rfl, fun _ => trivial⟩

/-- **Main theorem on x86.** The shared machine implements the kernel; the kernel is
noninterfering and provides every timing-noninterfering design on the x86 machine at
the world-switch price `swc`. -/
theorem x86_end_to_end (G : Grounded (VM C) Tn) (s : MSt) (hI : Inv C s)
    (hG : NI .included (G.toDesign (kp C).out) s) :
    (∀ u t, WF C t → hobs C u t (h0 s) = view u (((kp C).Kernel Tn).run t ((kp C).init s))) ∧
    NI .included ((kp C).Kernel Tn) ((kp C).init s) ∧
    Provides ((kp C).Kernel Tn) (G.toDesign (kp C).out) ((kp C).init s) s (kp C).π :=
  ⟨fun u t hw => x86_refines_kernel C u t hw s hI, (kp C).secure_cost_complete .included G _ hG⟩

end FormLang.X86.Link
