import FormLang.TenancyJointMachine
import FormLang.TenancyShared

/-!
# The six-channel joint machine plus the coupled shared-state machine

`TenancyJointMachine.JM` drives six channel states in one step. `TenancyShared` has
one coupled state where the TLB, the cache, the page walker, transient loads and
coherence interact. This file adds the coupled machine as a seventh component of the
synchronous product, so one joint operation also performs a coupled translate-and-access.

* `DSh`: the coupled machine as a `Design`. Its operations are the CAS-free ones (a CAS
  by another tenant is observable: `Shared.cas_leaks`), with costs mapped to
  `Link.Res`. `coh` is dropped, which is exact because it is `0` without CAS
  (`dsh_coh_zero`).
* `DShR`: the dedicated-machine-per-tenant reference (`Shared.rstep`).
* `dsh_ni`, `dsh_provides` (price `0`).
* `JMS := dprod JM DSh`, `JES := dprod JE DShR`; `jms_theorem`: NI with timing included
  and cost-complete, price `0` in every resource.

Limits: the shared CAS sequence is declassified in `Shared.shared_ni` but cannot be
expressed by the Design-level `NI`, so CAS is excluded from the product. The coupled
component's state is still separate from the other six components' states. The sum is
synchronous, not a single shared state across all seven components.
-/

namespace FormLang.Tenancy.JointShared

open Compose Joint Machine Link2 JointMachine
open Link (Res toCost)

variable {Tn : Type} [DecidableEq Tn]

section
variable (n : Nat) (own : Nat → Tn) (sh : Nat → Bool) (pte : Nat → Nat)
  (msk : Tn → Nat → Nat) (pin : Tn → Nat)

/-- Coupled-machine cost as a `Link.Res` cost (`coh` is `0` on CAS-free traces). -/
def scost (c : Shared.C) : Cost Res := toCost ⟨c.instr, c.cmiss, c.tmiss, 0⟩

/-- The coupled machine as a design over CAS-free operations. -/
abbrev DSh : Design Res Tn where
  Op := {p : Tn × Shared.Op // p.2.isCas = false}
  St := Shared.S Tn
  owner p := p.1.1
  step p s := let r := Shared.step n own sh pte msk pin p.1.1 p.1.2 s
    (r.1, r.2.1, scost r.2.2)

/-- The reference: a dedicated coupled machine per tenant. -/
abbrev DShR : Design Res Tn where
  Op := {p : Tn × Shared.Op // p.2.isCas = false}
  St := Tn → Shared.S Tn
  owner p := p.1.1
  step p σ := let r := Shared.rstep n own sh pte msk pin p.1.1 p.1.2 σ
    (r.1, r.2.1, scost r.2.2)

theorem dsh_coh_zero (u : Tn) (o : Shared.Op) (ho : o.isCas = false) (s : Shared.S Tn) :
    (Shared.step n own sh pte msk pin u o s).2.2.coh = 0 := by
  cases o with
  | ld a => simp only [Shared.step]; split <;> simp [Shared.acc, Shared.nop] <;> split <;> rfl
  | st a v => simp only [Shared.step]; split <;> simp [Shared.acc, Shared.nop] <;> split <;> rfl
  | spec i => simp only [Shared.step]; split <;> rfl
  | cas => simp [Shared.Op.isCas] at ho

def ev (x : Nat × Shared.C) : Nat × Cost Res := (x.1, scost x.2)

theorem dsh_view (u : Tn) : ∀ (t : List (DSh n own sh pte msk pin).Op) (s : Shared.S Tn),
    view u ((DSh n own sh pte msk pin).run t s) =
      (Shared.obs n own sh pte msk pin u (t.map Subtype.val) s).map ev
  | [], _ => rfl
  | o :: t, s => by
    have ih := dsh_view u t (Shared.step n own sh pte msk pin o.1.1 o.1.2 s).1
    have e : (DSh n own sh pte msk pin).run (o :: t) s =
        (o.1.1, ev (Shared.step n own sh pte msk pin o.1.1 o.1.2 s).2) ::
          (DSh n own sh pte msk pin).run t (Shared.step n own sh pte msk pin o.1.1 o.1.2 s).1 := rfl
    rw [e, view_cons, ih]
    obtain ⟨⟨v, op⟩, _⟩ := o
    by_cases h : v = u <;> simp [Shared.obs, h]

theorem dshr_view (u : Tn) : ∀ (t : List (DShR n own sh pte msk pin).Op) (σ : Tn → Shared.S Tn),
    view u ((DShR n own sh pte msk pin).run t σ) =
      (Shared.robs n own sh pte msk pin u (t.map Subtype.val) σ).map ev
  | [], _ => rfl
  | o :: t, σ => by
    have ih := dshr_view u t (Shared.rstep n own sh pte msk pin o.1.1 o.1.2 σ).1
    have e : (DShR n own sh pte msk pin).run (o :: t) σ =
        (o.1.1, ev (Shared.rstep n own sh pte msk pin o.1.1 o.1.2 σ).2) ::
          (DShR n own sh pte msk pin).run t (Shared.rstep n own sh pte msk pin o.1.1 o.1.2 σ).1 := rfl
    rw [e, view_cons, ih]
    obtain ⟨⟨v, op⟩, _⟩ := o
    by_cases h : v = u <;> simp [Shared.robs, h]

theorem dsh_purge (u : Tn) (t : List (DSh n own sh pte msk pin).Op) :
    ((DSh n own sh pte msk pin).purge u t).map Subtype.val = Shared.purge u (t.map Subtype.val) := by
  induction t with
  | nil => rfl
  | cons o t ih =>
    by_cases h : o.1.1 = u
    · simp only [Design.purge, Shared.purge, List.filter_cons, h, decide_true, ↓reduceIte,
        List.map_cons] at ih ⊢
      exact congrArg _ ih
    · simp only [Design.purge, Shared.purge, List.filter_cons, h, decide_false,
        List.map_cons] at ih ⊢
      exact ih

theorem lrel_of_eq (π : Cost Res) : ∀ l : List (Nat × Cost Res),
    LRel (fun a b => a.1 = b.1 ∧ a.2 ≤ b.2 + π) l l
  | [] => .nil
  | x :: l => .cons ⟨rfl, fun r => by simp [Cost.add_get]⟩ (lrel_of_eq π l)

section Fix
variable (so : Nat → Option Tn)
  (hcol : ∀ a, sh a = false → so (a % n) = some (own a))
  (hpte : ∀ a, sh a = false → so (pte a % n) = some (own a))
  (hshc : ∀ c, sh c = true → so (c % n) = none)
include hcol hpte hshc

/-- The coupled machine is noninterfering with timing included (CAS-free operations). -/
theorem dsh_ni (s : Shared.S Tn) : NI .included (DSh n own sh pte msk pin) s := by
  intro u t
  rw [map_mask_incl, map_mask_incl, dsh_view, dsh_view, dsh_purge,
    Shared.strict_ni n pte msk pin hcol hpte hshc u _ s]
  intro p hp
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
  exact o.2

/-- The coupled machine provides the dedicated-machine reference at price `0`. -/
theorem dsh_provides (s : Shared.S Tn) :
    Provides (DSh n own sh pte msk pin) (DShR n own sh pte msk pin) s (fun _ => s) 0 := by
  refine ⟨id, fun _ => rfl, fun u t => ?_⟩
  rw [List.map_id, dsh_view, dshr_view,
    ← Shared.shared_exact n own sh pte msk pin so hcol hpte hshc u _ s]
  exact lrel_of_eq 0 _
end Fix
end

/-! ## Seven components -/

section
variable (n : Nat) (own col : Nat → Tn) (K : Tn) (k : Nat → Nat) (P : Nat) (msk : Tn → Nat → Nat)
  (fs cI r sd : Nat) (pin : Tn → Nat) (sh : Nat → Bool) (pte : Nat → Nat)
  (mskS : Tn → Nat → Nat) (pinS : Tn → Nat)

/-- The six-channel joint machine with the coupled shared-state machine as a seventh
component. -/
abbrev JMS : Design Res Tn :=
  dprod (JM n own col K k P msk cI r sd pin) (DSh n own sh pte mskS pinS)

/-- Its reference: `JE` with a dedicated coupled machine per tenant. -/
abbrev JES (G : Grounded (VM n) Tn) : Design Res Tn :=
  dprod (JE n own K k P fs cI r sd pin G) (DShR n own sh pte mskS pinS)

/-- **Seven-component theorem**: NI with timing included, and cost-complete relative to
the reference (price `0` in every resource). -/
theorem jms_theorem (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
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
    NI .included (JMS n own col K k P msk cI r sd pin sh pte mskS pinS)
      ((h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC), sh0) ∧
    CostComplete (JMS n own col K k P msk cI r sd pin sh pte mskS pinS)
      (JES n own K k P fs cI r sd pin sh pte mskS pinS G)
      ((h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC), sh0)
      ((vm0 m, sE, sS, sB', sB2, sC), fun _ => sh0) := by
  have hj := joint_theorem n own col K k P msk fs cI r sd pin hn hcol G m hG hGW hk hmsk hfs hpin
    sK sE hsK hsE hm sS sB sB' sB2 sC hsC
  refine ⟨dprod_ni _ _ _ _ hj.1 (dsh_ni n own sh pte mskS pinS so hcolS hpte hshc sh0), ?_⟩
  have h := dprod_provides _ _ _ _ _ _ _ _ _ _ hj.2
    (dsh_provides n own sh pte mskS pinS so hcolS hpte hshc sh0)
  have e : ((0 : Cost Res) + 0) = 0 := Cost.ext (funext fun _ => rfl)
  rw [e] at h; exact h
end

end FormLang.Tenancy.JointShared
