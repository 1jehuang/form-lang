import FormLang.TenancyJoint

/-!
# The whole machine, synchronously composed: NI and cost-completeness

The six channels of `TenancyMachine` as designs (`Joint.toD`) and their synchronous
product `JM`: one joint operation of tenant `u` executes, in the same step, on the
colored kernel hardware (Link2), the kernel-PCID eviction set/TLB state, the
speculative (v1) cache, the BTB, the store buffer, and the multicore L1/LLC/bus.
Its cost is the sum of the six channel costs.

* `joint_ni`: `JM` is noninterfering with timing included.
* `joint_provides`: `JM` provides the reference machine `JE` (any grounded secure
  kernel design `G` for the kernel tier, flush-free eviction `epre`, fencing, IBPB, SSBD;
  the cores channel is compared with itself) at price
  `0 + (0 + (0 + (0 + (0 + 0))))`, the sum of the per-channel prices;
  `joint_cost_complete`: hence cost-complete.
-/

namespace FormLang.Tenancy.JointMachine

open Compose Joint Machine Link2
open Link (Res toCost)

variable {Tn : Type} [DecidableEq Tn]

/-- A cycle count as a cost (instructions). -/
def cyc (c : Nat) : Cost Res := toCost ⟨c, 0, 0, 0⟩

theorem cyc_le {a b : Nat} (h : a ≤ b) : cyc a ≤ cyc b + 0 := fun r => by
  cases r <;> simp [cyc, toCost, Cost.add_get] <;> omega

/-! ## 1. Kernel tier (colored hardware, Link2) -/

section
variable (n : Nat) (own col : Nat → Tn)

abbrev DK : Design Res Tn := toD (kernelC n own col) (OkOpC n own) id

theorem wf_val {C : Chan Tn} {wf : C.Op → Prop} (t : List {o : C.Op // wf o}) :
    ∀ o ∈ t.map Subtype.val, wf o := fun o ho => by
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 ho; exact x.2

theorem dk_ni (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn) (m : Nat → Nat)
    (hG : NI .included (G.toDesign (kpc n).out) (vm0 m)) :
    NI .included (DK n own col) (h0 (c0 (Tn := Tn) m)) :=
  toD_ni _ _ _ _ _ (kernel_ni n own col hcol G m hG) (fun t => wf_val t) _ rfl

/-- The hardware kernel tier provides every grounded secure design whose code is
well-formed, at price `0`. -/
theorem dk_provides (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn) (m : Nat → Nat)
    (hG : NI .included (G.toDesign (kpc n).out) (vm0 m))
    (hGW : ∀ o, Wq own (G.owner o) (G.code o)) :
    Provides (DK n own col) (G.toDesign (kpc n).out) (h0 (c0 (Tn := Tn) m)) (vm0 m) 0 := by
  refine ⟨fun e => ⟨(kpc n).tr G e, hGW e⟩, fun _ => rfl, fun u t => ?_⟩
  have hw : WFC n own (t.map ((kpc n).tr G)) := fun o ho => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ho; exact hGW x
  have e := toD_view (R := Res) (kernelC n own col) (OkOpC n own) id u
    (t.map fun e => ⟨(kpc n).tr G e, hGW e⟩) (h0 (c0 m))
  rw [List.map_map, List.map_id] at e
  have e2 : (Subtype.val ∘ fun e => (⟨(kpc n).tr G e, hGW e⟩ : {o // OkOpC n own o})) =
    (kpc n).tr G := rfl
  rw [e2, kernel_obs, (colored_end_to_end n hcol G m hG).1 u _ hw,
    (kpc n).universal_included G (vm0 m) hG u t] at e
  rw [e]; exact KParams.lrel_of_eq 0
end

/-! ## 2–4. Spectre v1 (mask vs fence), v2 (tagged vs IBPB), v4 (per-buffer vs SSBD) -/

section
variable (own : Nat → Tn) (P : Nat) (msk : Tn → Nat → Nat) (fs cI r sd : Nat)

def scv (x : Nat × Nat) : Nat × Cost Res := (x.1, cyc x.2)
def ccv (x : Nat) : Nat × Cost Res := (0, cyc x)

abbrev DS : Design Res Tn := toD (specC own P msk) (fun _ => True) scv
abbrev fenceC : Chan Tn := pairChan (fun u o s =>
  ((Spec.mstep own P (Spec.fenceM fs) u o s).1, (Spec.mstep own P (Spec.fenceM fs) u o s).2))
abbrev DF : Design Res Tn := toD (fenceC own P fs) (fun _ => True) scv

abbrev DB : Design Res Tn := toD (btbC (Tn := Tn) cI r) (fun _ => True) ccv
abbrev ibpbC : Chan Tn := pairChan (fun u t s => SpecV2.Btb.step (Tn := Tn) cI r .ibpb u t s)
abbrev DI : Design Res Tn := toD (ibpbC (Tn := Tn) cI r) (fun _ => True) ccv

abbrev DSB : Design Res Tn := toD (ssbC (Tn := Tn) sd) (fun _ => True) ccv
abbrev ssbdC : Chan Tn := pairChan (fun u o s => SpecV2.Ssb.step (Tn := Tn) sd .ssbd u o s)
abbrev DSD : Design Res Tn := toD (ssbdC (Tn := Tn) sd) (fun _ => True) ccv

theorem ds_ni (hmsk : ∀ u i, own (msk u i) = u) (s : Spec.S Tn) : NI .included (DS own P msk) s :=
  toD_ni _ _ _ _ _ (spec_ni own P msk hmsk) (fun _ => trivial) s trivial

theorem db_ni (s : SpecV2.Btb.S Tn) : NI .included (DB (Tn := Tn) cI r) s :=
  toD_ni _ _ _ _ _ (btb_ni cI r) (fun _ => trivial) s trivial

theorem dsb_ni (s : SpecV2.Ssb.S Tn) : NI .included (DSB (Tn := Tn) sd) s :=
  toD_ni _ _ _ _ _ (ssb_ni sd) (fun _ => trivial) s trivial

/-- v1: masking provides fencing at price `0` when `1 ≤ fs` (masked runs keep a
superset of the fenced cache, so loads are never slower). -/
theorem ds_provides (hfs : 1 ≤ fs) (s : Spec.S Tn) :
    Provides (DS own P msk) (DF own P fs) s s 0 := by
  refine toD_sim (specC own P msk) (fenceC own P fs) _ _ scv scv id (fun _ => rfl)
    (fun s1 s2 => s1.mem = s2.mem ∧ ∀ v b, s2.c v b = true → s1.c v b = true) 0
    (fun ⟨(u, o), _⟩ s1 s2 ⟨hm, hc⟩ => ?_) s s ⟨rfl, fun _ _ h => h⟩
  cases o with
  | ld a =>
    simp only [id, pairChan, Spec.mstep, scv]
    by_cases ha : own a = u
    · simp only [ha, ↓reduceIte, Spec.touch, hm]
      refine ⟨⟨(by trivial), fun v b h => ?_⟩, (by trivial), cyc_le ?_⟩
      · by_cases e : v = u ∧ b = a <;> simp_all
      · by_cases e : s2.c u a = true
        · simp [e, hc _ _ e]
        · by_cases e2 : s1.c u a = true <;> simp [e, e2]
    · simp only [ha, ↓reduceIte]; exact ⟨⟨hm, hc⟩, (by trivial), cyc_le (Nat.le_refl _)⟩
  | st a v =>
    simp only [id, pairChan, Spec.mstep, scv]
    by_cases ha : own a = u
    · simp only [ha, ↓reduceIte, hm]; exact ⟨⟨(by trivial), hc⟩, (by trivial), cyc_le (Nat.le_refl _)⟩
    · simp only [ha, ↓reduceIte]; exact ⟨⟨hm, hc⟩, (by trivial), cyc_le (Nat.le_refl _)⟩
  | call i =>
    simp only [id, pairChan, Spec.mstep, scv, Spec.maskM, Spec.fenceM, Spec.touch, hm]
    refine ⟨⟨(by trivial), fun v b h => ?_⟩, (by trivial), cyc_le (by omega)⟩
    by_cases e : v = u ∧ b = P + s2.mem (msk u i) <;> simp_all

/-- v2: tagged BTB provides IBPB at price `0`. -/
theorem db_provides (s s' : SpecV2.Btb.S Tn) : Provides (DB (Tn := Tn) cI r) (DI cI r) s s' 0 := by
  refine toD_sim (btbC (Tn := Tn) cI r) (ibpbC cI r) _ _ ccv ccv id (fun _ => rfl) (fun _ _ => True) 0
    (fun ⟨(u, t), _⟩ s1 s2 _ => ⟨trivial, (by trivial), cyc_le ?_⟩) s s' trivial
  simp only [id, pairChan, SpecV2.Btb.step]; split <;> omega

/-- v4: per-tenant buffer provides SSBD at price `0` (it keeps a superset of the
probe-cache lines). -/
theorem dsb_provides (s : SpecV2.Ssb.S Tn) : Provides (DSB (Tn := Tn) sd) (DSD sd) s s 0 := by
  refine toD_sim (ssbC (Tn := Tn) sd) (ssbdC sd) _ _ ccv ccv id (fun _ => rfl)
    (fun s1 s2 => ∀ v i, s2.pc v i = true → s1.pc v i = true) 0
    (fun ⟨(u, o), _⟩ s1 s2 hc => ?_) s s (fun _ _ h => h)
  cases o with
  | call v =>
    simp only [id, pairChan, SpecV2.Ssb.step, ccv]
    refine ⟨fun w i h => ?_, (by trivial), cyc_le (by simp)⟩
    by_cases e : w = u <;> simp_all [SpecV2.Ssb.tupd]
  | probe i =>
    simp only [id, pairChan, SpecV2.Ssb.step, ccv]
    refine ⟨fun w j h => ?_, (by trivial), cyc_le ?_⟩
    · simp only [SpecV2.Ssb.tupd] at h ⊢
      by_cases e : w = u <;> by_cases e' : j = i <;> simp_all
    · by_cases e : s2.pc u i = true
      · simp [e, hc _ _ e]
      · by_cases e2 : s1.pc u i = true <;> simp [e, e2]
end

/-! ## 5. Kernel-PCID eviction (vs flush-and-reload `epre`), 6. cores -/

section
variable (n : Nat) (own : Nat → Tn) (K : Tn) (k : Nat → Nat)

def ecv (x : Nat × SetHw.C) : Nat × Cost Res := (x.1, toCost x.2)

/-- Well-formed tenant accesses: not the kernel, own address, never a kernel line. -/
def kwf (o : Tn × SetHw.Op) : Prop := o.1 ≠ K ∧ own o.2.addr = o.1 ∧ k (o.2.addr % n) ≠ o.2.addr

abbrev DE : Design Res Tn := toD (evictC n own K k) (kwf n own K k) ecv
abbrev epreC : Chan Tn := pairChan (fun u o s =>
  ((SetHw.step n own (SetHw.epre n k) u o s).1, (SetHw.step n own (SetHw.epre n k) u o s).2))
abbrev DP : Design Res Tn := toD (epreC n own k) (kwf n own K k) ecv

theorem de_ni (hn : 0 < n) (hk : ∀ j, j < n → k j % n = j) (s : SetHw.S Tn) (hs : SetHw.KInv n K k s) :
    NI .included (DE n own K k) s :=
  toD_ni _ _ _ _ _ (evict_ni n own K k hn hk) (fun t p hp => wf_val t p hp) s hs

/-- Kernel-PCID eviction provides flush-and-reload eviction at price `0` (exact
per-step costs `kstep`/`estep`, same memory). -/
theorem de_provides (hn : 0 < n) (hk : ∀ j, j < n → k j % n = j) (s1 s2 : SetHw.S Tn)
    (h1 : SetHw.KInv n K k s1) (h2 : SetHw.EInv n k s2) (hm : s1.mem = s2.mem) :
    Provides (DE n own K k) (DP n own K k) s1 s2 0 := by
  refine toD_sim (evictC n own K k) (epreC n own k) _ _ ecv ecv id (fun _ => rfl)
    (fun a b => SetHw.KInv n K k a ∧ SetHw.EInv n k b ∧ a.mem = b.mem) 0
    (fun x s1 s2 hr => ?_) s1 s2 ⟨h1, h2, hm⟩
  obtain ⟨⟨u, o⟩, huK, ho, hko⟩ := x
  obtain ⟨h1, h2, hm⟩ := hr
  obtain ⟨a1, a2, a3, a4⟩ := SetHw.kstep n own K k hn hk u o s1 h1 huK ho hko
  obtain ⟨b1, b2, b3, b4⟩ := SetHw.estep n (own := own) k hn hk u o s2 h2 ho hko
  simp only [id, pairChan, ecv, a2, b2, hm]
  refine ⟨⟨a1, b1, funext fun a => ?_⟩, (by trivial), fun r => ?_⟩
  · by_cases e : a = o.addr
    · subst e; rw [a4, b4, hm]
    · rw [a3 _ e, b3 _ e, hm]
  · cases r <;> simp [toCost, Cost.add_get] <;> omega
end

section
variable (n : Nat) (own : Nat → Tn) (pin : Tn → Nat)

/-- Cores: L1 and LLC misses as cache misses. -/
def ocv (x : Nat × Nat) : Nat × Cost Res := (0, toCost ⟨0, x.1 + x.2, 0, 0⟩)

abbrev DC : Design Res Tn := toD (concC n own pin) (fun _ => True) ocv

theorem dc_ni (hpin : ∀ v w, pin v = pin w → v = w) (col : Nat → Tn) (hcol : ∀ a, own a = col (a % n))
    (s : Conc.S) (hs : Conc.Inv own pin s) : NI .included (DC n own pin) s :=
  toD_ni _ _ _ _ _ (conc_ni n own pin hpin col hcol) (fun _ => trivial) s hs
end

/-! ## The joint machine -/

section
variable (n : Nat) (own col : Nat → Tn) (K : Tn) (k : Nat → Nat) (P : Nat) (msk : Tn → Nat → Nat)
  (fs cI r sd : Nat) (pin : Tn → Nat)

/-- The synchronously composed machine: one joint op drives all six channels. -/
abbrev JM : Design Res Tn :=
  dprod (DK n own col) (dprod (DE n own K k) (dprod (DS own P msk)
    (dprod (DB (Tn := Tn) cI r) (dprod (DSB (Tn := Tn) sd) (DC n own pin)))))

/-- The reference machine: a grounded secure kernel design `G`, flush-and-reload
eviction, fencing, IBPB, SSBD, and the same cores channel. -/
abbrev JE (G : Grounded (VM n) Tn) : Design Res Tn :=
  dprod (G.toDesign (kpc n).out) (dprod (DP n own K k) (dprod (DF own P fs)
    (dprod (DI (Tn := Tn) cI r)
      (dprod (DSD (Tn := Tn) sd) (DC n own pin)))))

/-- **Whole-machine noninterference** (timing included) of the synchronous composition. -/
theorem joint_ni (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (m : Nat → Nat) (hG : NI .included (G.toDesign (kpc n).out) (vm0 m))
    (hk : ∀ j, j < n → k j % n = j) (hmsk : ∀ u i, own (msk u i) = u)
    (hpin : ∀ v w, pin v = pin w → v = w)
    (sK : SetHw.S Tn) (hsK : SetHw.KInv n K k sK) (sS : Spec.S Tn) (sB : SpecV2.Btb.S Tn)
    (sB2 : SpecV2.Ssb.S Tn) (sC : Conc.S) (hsC : Conc.Inv own pin sC) :
    NI .included (JM n own col K k P msk cI r sd pin) (h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC) :=
  dprod_ni _ _ _ _ (dk_ni n own col hcol G m hG)
    (dprod_ni _ _ _ _ (de_ni n own K k hn hk sK hsK)
      (dprod_ni _ _ _ _ (ds_ni own P msk hmsk sS)
        (dprod_ni _ _ _ _ (db_ni cI r sB)
          (dprod_ni _ _ _ _ (dsb_ni sd sB2) (dc_ni n own pin hpin col hcol sC hsC)))))

/-- **Whole-machine price = sum of the per-channel prices** (each `0`). -/
theorem joint_provides (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (m : Nat → Nat) (hG : NI .included (G.toDesign (kpc n).out) (vm0 m))
    (hGW : ∀ o, Wq own (G.owner o) (G.code o))
    (hk : ∀ j, j < n → k j % n = j) (hfs : 1 ≤ fs)
    (sK sE : SetHw.S Tn) (hsK : SetHw.KInv n K k sK) (hsE : SetHw.EInv n k sE) (hm : sK.mem = sE.mem)
    (sS : Spec.S Tn) (sB sB' : SpecV2.Btb.S Tn) (sB2 : SpecV2.Ssb.S Tn) (sC : Conc.S) :
    Provides (JM n own col K k P msk cI r sd pin) (JE n own K k P fs cI r sd pin G)
      (h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC) (vm0 m, sE, sS, sB', sB2, sC)
      (0 + (0 + (0 + (0 + (0 + 0))))) :=
  dprod_provides _ _ _ _ _ _ _ _ _ _ (dk_provides n own col hcol G m hG hGW)
    (dprod_provides _ _ _ _ _ _ _ _ _ _ (de_provides n own K k hn hk sK sE hsK hsE hm)
      (dprod_provides _ _ _ _ _ _ _ _ _ _ (ds_provides own P msk fs hfs sS)
        (dprod_provides _ _ _ _ _ _ _ _ _ _ (db_provides cI r sB sB')
          (dprod_provides _ _ _ _ _ _ _ _ _ _ (dsb_provides sd sB2) (provides_refl (DC n own pin) sC)))))

/-- **The single theorem**: the synchronously composed machine is noninterfering with
timing included, and cost-complete relative to the reference machine built from any
grounded secure kernel design and the listed secure alternatives. -/
theorem joint_theorem (hn : 0 < n) (hcol : ∀ a, own a = col (a % n)) (G : Grounded (VM n) Tn)
    (m : Nat → Nat) (hG : NI .included (G.toDesign (kpc n).out) (vm0 m))
    (hGW : ∀ o, Wq own (G.owner o) (G.code o))
    (hk : ∀ j, j < n → k j % n = j) (hmsk : ∀ u i, own (msk u i) = u) (hfs : 1 ≤ fs)
    (hpin : ∀ v w, pin v = pin w → v = w)
    (sK sE : SetHw.S Tn) (hsK : SetHw.KInv n K k sK) (hsE : SetHw.EInv n k sE) (hm : sK.mem = sE.mem)
    (sS : Spec.S Tn) (sB sB' : SpecV2.Btb.S Tn) (sB2 : SpecV2.Ssb.S Tn) (sC : Conc.S)
    (hsC : Conc.Inv own pin sC) :
    NI .included (JM n own col K k P msk cI r sd pin) (h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC) ∧
    CostComplete (JM n own col K k P msk cI r sd pin) (JE n own K k P fs cI r sd pin G)
      (h0 (c0 (Tn := Tn) m), sK, sS, sB, sB2, sC) (vm0 m, sE, sS, sB', sB2, sC) := by
  refine ⟨joint_ni n own col K k P msk cI r sd pin hn hcol G m hG hk hmsk hpin sK hsK sS sB sB2 sC hsC, ?_⟩
  have h := joint_provides n own col K k P msk fs cI r sd pin hn hcol G m hG hGW hk hfs sK sE hsK hsE hm
    sS sB sB' sB2 sC
  have e : (0 + (0 + (0 + (0 + (0 + 0)))) : Cost Res) = 0 := Cost.ext (funext fun _ => rfl)
  rw [e] at h; exact h
end

end FormLang.Tenancy.JointMachine
