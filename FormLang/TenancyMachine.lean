import FormLang.TenancyCompose
import FormLang.TenancyLink2Color
import FormLang.TenancySetEvict
import FormLang.TenancySpecMit
import FormLang.TenancySpecV2
import FormLang.TenancyConc

/-!
# The composed machine

One machine whose state is the disjoint product of all channel states and whose
operations are routed to channels (`Compose.sum`):

1. `kernelC`: the whole two-tier kernel on colored caches + PCID TLB, through Link2
   (Linux tier, side-door programs, snapshots, fork, share).
2. `evictC`: kernel-PCID eviction switch (no flushes).
3. `specC`: side-door calls with Spectre-v1 index masking.
4. `btbC`: indirect branches with a tagged BTB.
5. `ssbC`: side-door calls through a per-tenant scratch buffer (store bypass).
6. `concC`: pinned cores with private L1s, colored LLC, write-invalidate coherence,
   TDMA bus.

`machine_ni`: the composed machine is noninterfering, timing included, for
well-formed traces from well-formed states. `machine_theorem` adds the kernel's
cost-completeness. `capstone'` re-derives each channel's NI from the machine theorem
through `sum_ni_left`/`sum_ni_right` (projection), so the capstone is a corollary.

Scope: the channels have disjoint state and each operation drives one channel.
Interactions between channels sharing hardware state (for example a BTB-induced
transient load hitting the cache) are not modelled. `Compose.prod_ni` supports such
synchronous pairing, but no shared-state interaction model is built here.
-/

namespace FormLang.Tenancy.Machine

open Compose

variable {Tn : Type} [DecidableEq Tn]

/-! ## Channels whose operations are tagged with a tenant -/

abbrev pairChan {X St Out : Type} (st : Tn → X → St → St × Out) : Chan Tn where
  Op := Tn × X
  St := St
  Out := Out
  owner := Prod.fst
  step o s := st o.1 o.2 s

theorem pair_obs_cons {X St Out : Type} (st : Tn → X → St → St × Out) (u v : Tn) (o : X)
    (t : List (Tn × X)) (s : St) : (pairChan st).obs u ((v, o) :: t) s =
      (if v = u then [(st v o s).2] else []) ++ (pairChan st).obs u t (st v o s).1 := rfl

theorem pair_obs {X St Out : Type} (st : Tn → X → St → St × Out) (f : Tn → List (Tn × X) → St → List Out)
    (hnil : ∀ u s, f u [] s = [])
    (hcons : ∀ u v o t s, f u ((v, o) :: t) s = (if v = u then [(st v o s).2] else []) ++ f u t (st v o s).1) (u : Tn) :
    ∀ t s, (pairChan st).obs u t s = f u t s
  | [], s => (hnil u s).symm
  | (v, o) :: t, s => by
    rw [pair_obs_cons, hcons]; exact congrArg _ (pair_obs st f hnil hcons u t _)

theorem pair_purge {X St Out : Type} (st : Tn → X → St → St × Out) (u : Tn) (t : List (Tn × X)) :
    (pairChan st).purge u t = t.filter (fun p => p.1 = u) := rfl

/-- Unwinding for tenant-tagged channels. -/
theorem pair_unwind {X St Out : Type} (st : Tn → X → St → St × Out) (I : St → Prop)
    (R : Tn → St → St → Prop)
    (hI : ∀ v o s, I s → I (st v o s).1)
    (ho : ∀ u v o s s', v ≠ u → I s → I s' → R u s s' → R u (st v o s).1 s')
    (hs : ∀ u o s s', I s → I s' → R u s s' → R u (st u o s).1 (st u o s').1 ∧ (st u o s).2 = (st u o s').2)
    (hr : ∀ u s, R u s s) : (pairChan st).NIw (fun _ => True) I := by
  intro u t s _ hi
  suffices ∀ t s s', I s → I s' → R u s s' → (pairChan st).obs u t s = (pairChan st).obs u ((pairChan st).purge u t) s' from
    this t s s hi hi (hr u s)
  intro t; induction t with
  | nil => intro _ _ _ _ _; rfl
  | cons p t ih =>
    intro s s' h1 h2 h
    obtain ⟨v, o⟩ := p
    by_cases hv : v = u
    · subst hv
      obtain ⟨r1, r2⟩ := hs v o s s' h1 h2 h
      rw [pair_purge] at ih ⊢
      rw [List.filter_cons_of_pos (by simp), pair_obs_cons, pair_obs_cons, if_pos rfl, if_pos rfl, r2]
      exact congrArg _ (ih _ _ (hI _ _ _ h1) (hI _ _ _ h2) r1)
    · simp only [Chan.obs, Chan.purge, List.filter_cons, pairChan, hv, decide_false, ↓reduceIte,
        List.nil_append] at ih ⊢
      exact ih _ _ (hI _ _ _ h1) h2 (ho u v o s s' hv h1 h2 h)

/-! ## 1. Kernel channel (Link2, colored) -/

section
variable (n : Nat) (own : Nat → Tn) (col : Nat → Tn)
open Link2

abbrev kernelC : Chan Tn where
  Op := (kpc n).Op Tn
  St := HS Tn
  Out := Nat × Cost Link.Res
  owner := (kpc n).owner
  step o h := ((hstepC n own col o h).1, (hstepC n own col o h).2)

theorem kernel_obs (u : Tn) : ∀ t h, (kernelC n own col).obs u t h = hobsC n own col u t h
  | [], _ => rfl
  | o :: t, h => by
    simp only [Chan.obs, hobsC]; exact congrArg _ (kernel_obs u t _)

theorem wfc_filter (p : (kpc n).Op Tn → Bool) (t : List ((kpc n).Op Tn)) (h : WFC n own t) :
    WFC n own (t.filter p) := fun o ho => h o (List.mem_filter.1 ho).1

theorem kernel_ni (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn) (m : Nat → Nat)
    (hG : NI .included (G.toDesign (kpc n).out) (vm0 m)) :
    (kernelC n own col).NIw (WFC n own) (· = h0 (c0 (Tn := Tn) m)) := by
  intro u t s hw hs
  subst hs
  obtain ⟨hr, hni, -⟩ := colored_end_to_end n hcol G m hG
  have hw' : WFC n own ((kernelC n own col).purge u t) := wfc_filter n own _ t hw
  have := hni u t
  have hm : (mask .included : Nat × Cost Link.Res → Nat × Cost Link.Res) = id := funext fun _ => rfl
  rw [hm, List.map_id, List.map_id] at this
  exact (kernel_obs n own col u t _).trans ((hr u t hw).trans (this.trans
    ((hr u _ hw').symm.trans (kernel_obs n own col u _ _).symm)))
end

/-! ## 2. Eviction channel -/

section
variable (n : Nat) (own : Nat → Tn) (K : Tn) (k : Nat → Nat)

abbrev evictC : Chan Tn := pairChan (fun u o s => ((SetHw.stepK n own K (SetHw.loads k n) u o s).1,
  (SetHw.stepK n own K (SetHw.loads k n) u o s).2))

theorem evict_ni (hn : 0 < n) (hk : ∀ j, j < n → k j % n = j) :
    (evictC n own K k).NIw (SetHw.KWF n own K k) (SetHw.KInv n K k) := by
  intro u t s hw hs
  have e := fun t s => pair_obs (Tn := Tn) (fun u o s => ((SetHw.stepK n own K (SetHw.loads k n) u o s).1,
    (SetHw.stepK n own K (SetHw.loads k n) u o s).2)) (SetHw.obsK n own K (SetHw.loads k n))
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) u t s
  exact (e t s).trans ((SetHw.kevict_ni n own K k hn hk u t hw s hs).trans (e _ s).symm)
end

/-! ## 3. Spectre v1 channel -/

section
variable (own : Nat → Tn) (P : Nat) (msk : Tn → Nat → Nat)

abbrev specC : Chan Tn := pairChan (fun u o s =>
  ((Spec.mstep own P (Spec.maskM msk) u o s).1, (Spec.mstep own P (Spec.maskM msk) u o s).2))

theorem spec_ni (hmsk : ∀ u i, own (msk u i) = u) : (specC own P msk).NIw (fun _ => True) (fun _ => True) := by
  intro u t s _ _
  have e := fun t s => pair_obs (Tn := Tn) (fun u o s =>
    ((Spec.mstep own P (Spec.maskM msk) u o s).1, (Spec.mstep own P (Spec.maskM msk) u o s).2))
    (Spec.mobs own P (Spec.maskM msk)) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) u t s
  exact (e t s).trans ((Spec.mask_ni own P msk hmsk u t s).trans (e _ s).symm)
end

/-! ## 4. BTB channel, 5. store-bypass channel -/

section
variable (cI r sd : Nat)

abbrev btbC : Chan Tn := pairChan (fun u t s => SpecV2.Btb.step (Tn := Tn) cI r .tagged u t s)

theorem btb_ni : (btbC (Tn := Tn) cI r).NIw (fun _ => True) (fun _ => True) := by
  intro u t s _ _
  have e := fun t s => pair_obs (Tn := Tn) (fun u t s => SpecV2.Btb.step (Tn := Tn) cI r .tagged u t s)
    (SpecV2.Btb.obs cI r .tagged) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) u t s
  exact (e t s).trans ((SpecV2.Btb.tagged_ni cI r u t s).trans (e _ s).symm)

abbrev ssbC : Chan Tn := pairChan (fun u o s => SpecV2.Ssb.step (Tn := Tn) sd .perbuf u o s)

theorem ssb_ni : (ssbC (Tn := Tn) sd).NIw (fun _ => True) (fun _ => True) := by
  intro u t s _ _
  have e := fun t s => pair_obs (Tn := Tn) (fun u o s => SpecV2.Ssb.step (Tn := Tn) sd .perbuf u o s)
    (SpecV2.Ssb.obs sd .perbuf) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) u t s
  exact (e t s).trans ((SpecV2.Ssb.perbuf_ni sd u t s).trans (e _ s).symm)
end

/-! ## 6. Cores channel (TDMA bus: contention-free, so a round is its interleaving) -/

section
variable (n : Nat) (own : Nat → Tn) (pin : Tn → Nat)

abbrev concC : Chan Tn := pairChan (fun u x s => Conc.step n own pin (fun _ => false) u x s)

theorem conc_ni (hpin : ∀ v w, pin v = pin w → v = w) (col : Nat → Tn) (hcol : ∀ a, own a = col (a % n)) :
    (concC n own pin).NIw (fun _ => True) (Conc.Inv own pin) :=
  pair_unwind _ (Conc.Inv own pin) (fun u => Conc.R pin col u)
    (fun v o s hs => Conc.inv_step n own pin (fun _ => false) hpin (fun _ => rfl) v o s hs)
    (fun u v o s s' hv hs _ h =>
      let a := (Conc.other_step n own pin (fun _ => false) hpin (fun _ => rfl) col hcol u v hv o s hs).1
      ⟨a.1.trans h.1, fun j hj => (a.2 j hj).trans (h.2 j hj)⟩)
    (fun u o s s' _ _ h => Conc.own_step n own pin (fun _ => false) hpin (fun _ => rfl) col hcol u o s s' h)
    (fun _ _ => ⟨rfl, fun _ _ => rfl⟩)
end

/-! ## The composed machine -/

section
open Link2
variable (n : Nat) (own col : Nat → Tn) (K : Tn) (k : Nat → Nat) (P : Nat) (msk : Tn → Nat → Nat)
  (cI r sd : Nat) (pin : Tn → Nat) (m : Nat → Nat)

/-- One machine: every op drives exactly one of the six channels. -/
abbrev machine : Chan Tn :=
  sum (kernelC n own col) (sum (evictC n own K k) (sum (specC own P msk)
    (sum (btbC (Tn := Tn) cI r) (sum (ssbC (Tn := Tn) sd) (concC n own pin)))))

/-- Well-formed traces of the machine. -/
abbrev MW (t : List (machine n own col K k P msk cI r sd pin).Op) : Prop :=
  WFC n own (lefts t) ∧ (SetHw.KWF n own K k (lefts (rights t)) ∧
    (True ∧ (True ∧ (True ∧ True))))

/-- Admissible initial states of the machine. -/
abbrev MI (s : (machine n own col K k P msk cI r sd pin).St) : Prop :=
  s.1 = h0 (c0 (Tn := Tn) m) ∧ (SetHw.KInv n K k s.2.1 ∧
    (True ∧ (True ∧ (True ∧ Conc.Inv own pin s.2.2.2.2.2))))

theorem machine_ni (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (hG : NI .included (G.toDesign (kpc n).out) (vm0 m)) (hk : ∀ j, j < n → k j % n = j)
    (hmsk : ∀ u i, own (msk u i) = u) (hpin : ∀ v w, pin v = pin w → v = w) :
    (machine n own col K k P msk cI r sd pin).NIw (MW n own col K k P msk cI r sd pin)
      (MI n own col K k P msk cI r sd pin m) :=
  sum_ni _ _ _ _ _ _ (kernel_ni n own col hcol G m hG)
    (sum_ni _ _ _ _ _ _ (evict_ni n own K k hn hk)
      (sum_ni _ _ _ _ _ _ (spec_ni own P msk hmsk)
        (sum_ni _ _ _ _ _ _ (btb_ni cI r)
          (sum_ni _ _ _ _ _ _ (ssb_ni sd) (conc_ni n own pin hpin col hcol)))))

/-- The single theorem: the composed machine is NI, and its kernel tier is cost-complete
relative to every grounded secure design (via Link2's whole-kernel refinement). -/
theorem machine_theorem (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (hG : NI .included (G.toDesign (kpc n).out) (vm0 m)) (hk : ∀ j, j < n → k j % n = j)
    (hmsk : ∀ u i, own (msk u i) = u) (hpin : ∀ v w, pin v = pin w → v = w) :
    (machine n own col K k P msk cI r sd pin).NIw (MW n own col K k P msk cI r sd pin)
      (MI n own col K k P msk cI r sd pin m) ∧
    (∀ u t, WFC n own t → hobsC n own col u t (h0 (c0 (Tn := Tn) m)) =
        view u (((kpc n).Kernel Tn).run t ((kpc n).init (vm0 m)))) ∧
    CostComplete ((kpc n).Kernel Tn) (G.toDesign (kpc n).out) ((kpc n).init (vm0 m)) (vm0 m) :=
  ⟨machine_ni n own col K k P msk cI r sd pin m hn hcol G hG hk hmsk hpin,
   (colored_end_to_end n hcol G m hG).1, (colored_end_to_end n hcol G m hG).2.2⟩

/-- Corollary: the kernel channel's NI is recovered from the machine's NI by projection
(traces using only kernel ops, any fixed side state satisfying the side invariants). -/
theorem kernel_of_machine (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (hG : NI .included (G.toDesign (kpc n).out) (vm0 m)) (hk : ∀ j, j < n → k j % n = j)
    (hmsk : ∀ u i, own (msk u i) = u) (hpin : ∀ v w, pin v = pin w → v = w)
    (s' : (sum (evictC n own K k) (sum (specC own P msk)
      (sum (btbC (Tn := Tn) cI r) (sum (ssbC (Tn := Tn) sd) (concC n own pin))))).St) :
    (kernelC n own col).NIw (fun t => MW n own col K k P msk cI r sd pin (t.map Sum.inl))
      (fun s => MI n own col K k P msk cI r sd pin m (s, s')) :=
  sum_ni_left _ _ _ _ (machine_ni n own col K k P msk cI r sd pin m hn hcol G hG hk hmsk hpin) s'

/-- Corollary: the side-channel half of the machine is NI on its own (projection). -/
theorem side_of_machine (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (hG : NI .included (G.toDesign (kpc n).out) (vm0 m)) (hk : ∀ j, j < n → k j % n = j)
    (hmsk : ∀ u i, own (msk u i) = u) (hpin : ∀ v w, pin v = pin w → v = w) :
    (sum (evictC n own K k) (sum (specC own P msk)
      (sum (btbC (Tn := Tn) cI r) (sum (ssbC (Tn := Tn) sd) (concC n own pin))))).NIw
      (fun t => MW n own col K k P msk cI r sd pin (t.map Sum.inr))
      (fun s => MI n own col K k P msk cI r sd pin m (h0 (c0 (Tn := Tn) m), s)) :=
  sum_ni_right _ _ _ _ (machine_ni n own col K k P msk cI r sd pin m hn hcol G hG hk hmsk hpin) _
end

end FormLang.Tenancy.Machine
