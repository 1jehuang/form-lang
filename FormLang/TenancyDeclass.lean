import FormLang.TenancyJointShared

/-!
# Declassified noninterference: CAS on shared lines in the seven-component machine

`TenancyJointShared` leaves CAS out of the product because the shared CAS sequence is
declassified (`Shared.shared_ni`) and the design-level `NI` cannot say so. Here:

* `NID tp D pub s0`: tenant `u`'s view of a trace equals its view of the trace keeping
  `u`'s operations **and** every public operation (`pub`). With `pub = false` it is `NI`
  (`nid_false_iff`), and `NI` implies `NID` for every `pub` (`ni_nid`).
* `dprod_nid`: an `NI` design times an `NID` design is `NID` (public = public in the
  second component).
* `DShC`: the coupled shared-state machine with **all** operations, CAS included;
  `dshc_nid` (CAS declassified, timing included), `dshc_provides` (price `0` against the
  dedicated-machine reference with CAS broadcast).
* `jmsc_theorem`: the seven-component machine with CAS: declassified NI with timing
  included, and cost-complete at price `0`.

Costs: coherence misses are counted as cache misses in `Link.Res` (`scostC`).
What is declassified: the order, issuers and operands of CAS on shared lines (and so
their coherence effects); nothing else.
-/

namespace FormLang.Tenancy.Declass

open Compose Joint Machine Link2 JointMachine JointShared
open Link (Res toCost)

variable {R : Type} {Tn : Type} [DecidableEq Tn]

/-! ## Declassified NI -/

/-- Keep `u`'s operations and every public one. -/
def dpurge (D : Design R Tn) (pub : D.Op → Bool) (u : Tn) (t : List D.Op) : List D.Op :=
  t.filter (fun o => decide (D.owner o = u) || pub o)

/-- **Declassified noninterference**: what `u` sees depends only on its own operations and
the public ones. -/
def NID (tp : Timing) (D : Design R Tn) (pub : D.Op → Bool) (s0 : D.St) : Prop :=
  ∀ u t, (view u (D.run t s0)).map (mask tp) = (view u (D.run (dpurge D pub u t) s0)).map (mask tp)

theorem purge_keep (D : Design R Tn) (u : Tn) (keep : D.Op → Bool)
    (hk : ∀ o, D.owner o = u → keep o = true) (t : List D.Op) :
    D.purge u (t.filter keep) = D.purge u t := by
  simp only [Design.purge, List.filter_filter]
  apply List.filter_congr
  intro o _
  by_cases h : D.owner o = u <;> simp [h, hk]

/-- `NI` implies declassified NI for every choice of public operations. -/
theorem ni_nid {tp : Timing} {D : Design R Tn} {s0 : D.St} (h : NI tp D s0) (pub : D.Op → Bool) :
    NID tp D pub s0 := by
  intro u t
  rw [h u t, h u (dpurge D pub u t), dpurge, purge_keep D u _ (fun o ho => by simp [ho])]

/-- With nothing public, declassified NI is NI. -/
theorem nid_false_iff {tp : Timing} {D : Design R Tn} {s0 : D.St} :
    NID tp D (fun _ => false) s0 ↔ NI tp D s0 := by
  have e : ∀ u t, dpurge D (fun _ => false) u t = D.purge u t := fun u t => by
    simp [dpurge, Design.purge]
  constructor
  · intro h u t; rw [h u t, e]
  · intro h u t; rw [h u t, e]

/-- **Product with a declassified component**: `NI` times `NID` is `NID`, the public
joint operations being those whose second component is public. -/
theorem dprod_nid (D E : Design R Tn) (pub : E.Op → Bool) (s : D.St) (s' : E.St)
    (hD : NI .included D s) (hE : NID .included E pub s') :
    NID .included (dprod D E) (fun p => pub p.1.2) (s, s') := by
  intro u t
  rw [map_mask_incl, map_mask_incl, dprod_view, dprod_view]
  have kD : ∀ x : List (dprod D E).Op, view u (D.run (x.map (p1 D E)) s) =
      view u (D.run (((dprod D E).purge u x).map (p1 D E)) s) := fun x => by
    have := hD u (x.map (p1 D E))
    rw [map_mask_incl, map_mask_incl] at this
    rw [this, (dprod_purge D E u x).1]
  have hp : (dprod D E).purge u (dpurge (dprod D E) (fun p => pub p.1.2) u t) =
      (dprod D E).purge u t :=
    purge_keep (dprod D E) u _ (fun o ho => by simp only [decide_eq_true ho, Bool.true_or]) t
  have hE2 : (dpurge (dprod D E) (fun p => pub p.1.2) u t).map (p2 D E) =
      dpurge E pub u (t.map (p2 D E)) := by
    simp only [dpurge, List.filter_map]
    congr 1
    apply List.filter_congr
    intro p _
    simp only [Function.comp, p2]
    rw [← p.2]
  have a := hE u (t.map (p2 D E))
  rw [map_mask_incl, map_mask_incl] at a
  rw [kD t, kD (dpurge _ _ u t), hp, hE2, ← a]

/-! ## The coupled machine with CAS -/

section
variable (n : Nat) (own : Nat → Tn) (sh : Nat → Bool) (pte : Nat → Nat)
  (msk : Tn → Nat → Nat) (pin : Tn → Nat)

/-- Coupled-machine cost in `Link.Res`; coherence misses count as cache misses. -/
def scostC (c : Shared.C) : Cost Res := toCost ⟨c.instr, c.cmiss + c.coh, c.tmiss, 0⟩

def evC (x : Nat × Shared.C) : Nat × Cost Res := (x.1, scostC x.2)

/-- The coupled machine with all operations, CAS included. -/
abbrev DShC : Design Res Tn where
  Op := Tn × Shared.Op
  St := Shared.S Tn
  owner p := p.1
  step p s := let r := Shared.step n own sh pte msk pin p.1 p.2 s
    (r.1, r.2.1, scostC r.2.2)

/-- Its reference: a dedicated coupled machine per tenant, CAS applied to every copy. -/
abbrev DShRC : Design Res Tn where
  Op := Tn × Shared.Op
  St := Tn → Shared.S Tn
  owner p := p.1
  step p σ := let r := Shared.rstep n own sh pte msk pin p.1 p.2 σ
    (r.1, r.2.1, scostC r.2.2)

/-- CAS operations are public. -/
def casPub (p : Tn × Shared.Op) : Bool := p.2.isCas

theorem dshc_view (u : Tn) : ∀ (t : List (Tn × Shared.Op)) (s : Shared.S Tn),
    view u ((DShC n own sh pte msk pin).run t s) = (Shared.obs n own sh pte msk pin u t s).map evC
  | [], _ => rfl
  | o :: t, s => by
    have ih := dshc_view u t (Shared.step n own sh pte msk pin o.1 o.2 s).1
    have e : (DShC n own sh pte msk pin).run (o :: t) s =
        (o.1, evC (Shared.step n own sh pte msk pin o.1 o.2 s).2) ::
          (DShC n own sh pte msk pin).run t (Shared.step n own sh pte msk pin o.1 o.2 s).1 := rfl
    rw [e, view_cons, ih]
    obtain ⟨v, op⟩ := o
    by_cases h : v = u <;> simp [Shared.obs, h]

theorem dshrc_view (u : Tn) : ∀ (t : List (Tn × Shared.Op)) (σ : Tn → Shared.S Tn),
    view u ((DShRC n own sh pte msk pin).run t σ) = (Shared.robs n own sh pte msk pin u t σ).map evC
  | [], _ => rfl
  | o :: t, σ => by
    have ih := dshrc_view u t (Shared.rstep n own sh pte msk pin o.1 o.2 σ).1
    have e : (DShRC n own sh pte msk pin).run (o :: t) σ =
        (o.1, evC (Shared.rstep n own sh pte msk pin o.1 o.2 σ).2) ::
          (DShRC n own sh pte msk pin).run t (Shared.rstep n own sh pte msk pin o.1 o.2 σ).1 := rfl
    rw [e, view_cons, ih]
    obtain ⟨v, op⟩ := o
    by_cases h : v = u <;> simp [Shared.robs, h]

theorem dshc_dpurge (u : Tn) (t : List (Tn × Shared.Op)) :
    dpurge (DShC n own sh pte msk pin) casPub u t = Shared.purgeS u t := rfl

section Fix
variable (so : Nat → Option Tn)
  (hcol : ∀ a, sh a = false → so (a % n) = some (own a))
  (hpte : ∀ a, sh a = false → so (pte a % n) = some (own a))
  (hshc : ∀ c, sh c = true → so (c % n) = none)
include hcol hpte hshc

/-- **The coupled machine with CAS is noninterfering, CAS declassified** (timing
included). -/
theorem dshc_nid (s : Shared.S Tn) : NID .included (DShC n own sh pte msk pin) casPub s := by
  intro u t
  rw [map_mask_incl, map_mask_incl, dshc_view, dshc_view, dshc_dpurge,
    ← Shared.shared_ni n pte msk pin hcol hpte hshc u t s]

/-- It provides the dedicated-machine reference (CAS included) at price `0`. -/
theorem dshc_provides (s : Shared.S Tn) :
    Provides (DShC n own sh pte msk pin) (DShRC n own sh pte msk pin) s (fun _ => s) 0 := by
  refine ⟨id, fun _ => rfl, fun u t => ?_⟩
  rw [List.map_id, dshc_view, dshrc_view,
    ← Shared.shared_exact n own sh pte msk pin so hcol hpte hshc u _ s]
  exact lrel_of_eq 0 _
end Fix
end

/-! ## Seven components with CAS -/

section
variable (n : Nat) (own col : Nat → Tn) (K : Tn) (k : Nat → Nat) (P : Nat) (msk : Tn → Nat → Nat)
  (fs cI r sd : Nat) (pin : Tn → Nat) (sh : Nat → Bool) (pte : Nat → Nat)
  (mskS : Tn → Nat → Nat) (pinS : Tn → Nat)

/-- The seven-component machine, CAS included. -/
abbrev JMSC : Design Res Tn :=
  dprod (JM n own col K k P msk cI r sd pin) (DShC n own sh pte mskS pinS)

abbrev JESC (G : Grounded (VM n) Tn) : Design Res Tn :=
  dprod (JE n own K k P fs cI r sd pin G) (DShRC n own sh pte mskS pinS)

/-- **Seven-component theorem with CAS**: declassified NI (the shared CAS sequence is
public) with timing included, and cost-complete relative to the reference (price `0`). -/
theorem jmsc_theorem (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (m : Nat → Nat) (hG : NI .included (G.toDesign (kpc n).out) (vm0 m))
    (hGW : ∀ o, Wq own (G.owner o) (G.code o))
    (hk : ∀ j, j < n → k j % n = j) (hmsk : ∀ u i, own (msk u i) = u) (hfs : 1 ≤ fs)
    (hpin : ∀ v w, pin v = pin w → v = w)
    (sK sE : SetHw.S Tn) (hsK : SetHw.KInv n K k sK) (hsE : SetHw.EInv n k sE) (hm : sK.mem = sE.mem)
    (sS : Spec.S Tn) (sB sB' : SpecV2.Btb.S Tn) (sB2 : SpecV2.Ssb.S Tn) (sC : Conc.S)
    (hsC : Conc.Inv own pin sC)
    (so : Nat → Option Tn)
    (hcolS : ∀ a, sh a = false → so (a % n) = some (own a))
    (hpte : ∀ a, sh a = false → so (pte a % n) = some (own a))
    (hshc : ∀ c, sh c = true → so (c % n) = none) (sh0 : Shared.S Tn) :
    NID .included (JMSC n own col K k P msk cI r sd pin sh pte mskS pinS) (fun p => casPub p.1.2)
      ((h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC), sh0) ∧
    CostComplete (JMSC n own col K k P msk cI r sd pin sh pte mskS pinS)
      (JESC n own K k P fs cI r sd pin sh pte mskS pinS G)
      ((h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC), sh0)
      ((vm0 m, sE, sS, sB', sB2, sC), fun _ => sh0) := by
  have hj := joint_theorem n own col K k P msk fs cI r sd pin hn hcol G m hG hGW hk hmsk hfs hpin
    sK sE hsK hsE hm sS sB sB' sB2 sC hsC
  refine ⟨dprod_nid _ _ _ _ _ hj.1 (dshc_nid n own sh pte mskS pinS so hcolS hpte hshc sh0), ?_⟩
  have h := dprod_provides _ _ _ _ _ _ _ _ _ _ hj.2
    (dshc_provides n own sh pte mskS pinS so hcolS hpte hshc sh0)
  have e : ((0 : Cost Res) + 0) = 0 := Cost.ext (funext fun _ => rfl)
  rw [e] at h; exact h
end

end FormLang.Tenancy.Declass
