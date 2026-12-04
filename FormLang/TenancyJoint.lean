import FormLang.TenancyMachine

/-!
# The joint machine: one operation drives every channel at once

`TenancyMachine` composed the six channels by interleaving (each op drives one
channel). Here they are composed *synchronously*: a joint operation is a tuple of
per-channel operations that all belong to the same tenant, and executes on every
channel in the same step (the Design-level analogue of `Compose.prod`). A tenant's
load therefore moves the kernel/colored hierarchy, the kernel-PCID eviction state,
the speculative (v1) cache, the BTB, the store buffer and the multicore L1/LLC/bus
in one step, and the cost of the step is the **sum** of the per-channel costs.
Every channel switches on the tenant change, so a context switch happens on all
channels in the same joint step.

Generic results (any designs):
* `toD`: a `Compose.Chan` with a per-op well-formedness and an output conversion is a
  `Design`; `toD_view`, `toD_ni` (channel NI gives design NI), `toD_sim`
  (a step simulation gives `Provides`).
* `dprod`: synchronous product of designs, result paired, cost summed;
  `dprod_view`, `dprod_ni`, and **`dprod_provides`**: if `D₁` provides `E₁` at
  `π₁` and `D₂` provides `E₂` at `π₂`, the product provides the product at
  `π₁ + π₂`. This is the additivity that `TenancyPareto` assumed.

Limits: channel states are still disjoint (each component owns its own state; the
coupling is that every op and every switch drives all of them together).
-/

namespace FormLang.Tenancy.Joint

open Compose

variable {R Tn : Type} [DecidableEq Tn]

/-! ## Channels as designs -/

/-- A channel, restricted to well-formed operations, with outputs converted to
`(result, cost)`. -/
abbrev toD (C : Chan Tn) (wf : C.Op → Prop) (cv : C.Out → Nat × Cost R) : Design R Tn where
  Op := {o : C.Op // wf o}
  St := C.St
  owner o := C.owner o.1
  step o s := ((C.step o.1 s).1, cv (C.step o.1 s).2)

theorem toD_view (C : Chan Tn) (wf : C.Op → Prop) (cv : C.Out → Nat × Cost R) (u : Tn) :
    ∀ (t : List {o : C.Op // wf o}) (s : C.St),
      view u ((toD C wf cv).run t s) = (C.obs u (t.map Subtype.val) s).map cv
  | [], _ => rfl
  | o :: t, s => by
    have ih := toD_view C wf cv u t (C.step o.1 s).1
    have e : (toD C wf cv).run (o :: t) s =
        (C.owner o.1, cv (C.step o.1 s).2) :: (toD C wf cv).run t (C.step o.1 s).1 := rfl
    rw [e, view_cons, ih]
    by_cases h : C.owner o.1 = u <;> simp [Chan.obs, h]

theorem toD_purge (C : Chan Tn) (wf : C.Op → Prop) (cv : C.Out → Nat × Cost R) (u : Tn)
    (t : List {o : C.Op // wf o}) :
    ((toD C wf cv).purge u t).map Subtype.val = C.purge u (t.map Subtype.val) := by
  induction t with
  | nil => rfl
  | cons o t ih =>
    by_cases h : C.owner o.1 = u
    · have h' : (toD C wf cv).owner o = u := h
      simp only [Design.purge, Chan.purge, List.filter_cons, h, h', decide_true, ↓reduceIte,
        List.map_cons] at ih ⊢
      exact congrArg _ ih
    · have h' : ¬ (toD C wf cv).owner o = u := h
      simp only [Design.purge, Chan.purge, List.filter_cons, h, h', decide_false,
        List.map_cons] at ih ⊢
      exact ih

/-- Channel noninterference (on well-formed traces from an invariant state) gives
design noninterference with timing included. -/
theorem toD_ni (C : Chan Tn) (wf : C.Op → Prop) (cv : C.Out → Nat × Cost R)
    (W : List C.Op → Prop) (I : C.St → Prop) (hC : C.NIw W I)
    (hW : ∀ t : List {o : C.Op // wf o}, W (t.map Subtype.val)) (s0 : C.St) (hI : I s0) :
    NI .included (toD C wf cv) s0 := by
  intro u t
  rw [map_mask_incl, map_mask_incl, toD_view, toD_view, toD_purge, hC u _ s0 (hW t) hI]

/-- A step simulation (same results, cost within `π`) gives `Provides`. -/
theorem toD_sim (C1 C2 : Chan Tn) (wf1 : C1.Op → Prop) (wf2 : C2.Op → Prop)
    (cv1 : C1.Out → Nat × Cost R) (cv2 : C2.Out → Nat × Cost R)
    (tr : {o : C2.Op // wf2 o} → {o : C1.Op // wf1 o}) (htr : ∀ o, C1.owner (tr o).1 = C2.owner o.1)
    (Rl : C1.St → C2.St → Prop) (π : Cost R)
    (hs : ∀ o s1 s2, Rl s1 s2 → Rl (C1.step (tr o).1 s1).1 (C2.step o.1 s2).1 ∧
      (cv1 (C1.step (tr o).1 s1).2).1 = (cv2 (C2.step o.1 s2).2).1 ∧
      (cv1 (C1.step (tr o).1 s1).2).2 ≤ (cv2 (C2.step o.1 s2).2).2 + π)
    (s1 : C1.St) (s2 : C2.St) (h0 : Rl s1 s2) :
    Provides (toD C1 wf1 cv1) (toD C2 wf2 cv2) s1 s2 π := by
  refine ⟨tr, htr, fun u t => ?_⟩
  induction t generalizing s1 s2 with
  | nil => exact .nil
  | cons o t ih =>
    obtain ⟨hr, h1, h2⟩ := hs o s1 s2 h0
    have e1 : (toD C1 wf1 cv1).run ((o :: t).map tr) s1 =
        (C2.owner o.1, cv1 (C1.step (tr o).1 s1).2) ::
          (toD C1 wf1 cv1).run (t.map tr) (C1.step (tr o).1 s1).1 := by
      show (C1.owner (tr o).1, _) :: _ = _; rw [htr]
    have e2 : (toD C2 wf2 cv2).run (o :: t) s2 =
        (C2.owner o.1, cv2 (C2.step o.1 s2).2) :: (toD C2 wf2 cv2).run t (C2.step o.1 s2).1 := rfl
    rw [e1, e2, view_cons, view_cons]
    by_cases h : C2.owner o.1 = u
    · simp only [h, ↓reduceIte]; exact .cons ⟨h1, h2⟩ (ih _ _ hr)
    · simp only [h, ↓reduceIte]; exact ih _ _ hr

/-! ## Synchronous product of designs -/

/-- Pairing of results (Cantor). -/
def pr (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

/-- One joint event: results paired, costs **added**. -/
def comb (a b : Nat × Cost R) : Nat × Cost R := (pr a.1 b.1, a.2 + b.2)

/-- Synchronous product: a joint operation is a pair of operations of the same tenant,
executed in the same step; its cost is the sum. -/
abbrev dprod (D E : Design R Tn) : Design R Tn where
  Op := {p : D.Op × E.Op // D.owner p.1 = E.owner p.2}
  St := D.St × E.St
  owner p := D.owner p.1.1
  step p s := (((D.step p.1.1 s.1).1, (E.step p.1.2 s.2).1),
    comb (D.step p.1.1 s.1).2 (E.step p.1.2 s.2).2)

section
variable (D E : Design R Tn)

abbrev p1 (p : (dprod D E).Op) : D.Op := p.1.1
abbrev p2 (p : (dprod D E).Op) : E.Op := p.1.2

theorem dprod_view (u : Tn) : ∀ (t : List (dprod D E).Op) (s : D.St) (s' : E.St),
    view u ((dprod D E).run t (s, s')) =
      List.zipWith comb (view u (D.run (t.map (p1 D E)) s)) (view u (E.run (t.map (p2 D E)) s'))
  | [], _, _ => rfl
  | p :: t, s, s' => by
    have ih := dprod_view u t (D.step p.1.1 s).1 (E.step p.1.2 s').1
    have e : (dprod D E).run (p :: t) (s, s') = (D.owner p.1.1,
        comb (D.step p.1.1 s).2 (E.step p.1.2 s').2) ::
          (dprod D E).run t ((D.step p.1.1 s).1, (E.step p.1.2 s').1) := rfl
    have eD : D.run ((p :: t).map (p1 D E)) s =
        (D.owner p.1.1, (D.step p.1.1 s).2) :: D.run (t.map (p1 D E)) (D.step p.1.1 s).1 := rfl
    have eE : E.run ((p :: t).map (p2 D E)) s' =
        (E.owner p.1.2, (E.step p.1.2 s').2) :: E.run (t.map (p2 D E)) (E.step p.1.2 s').1 := rfl
    rw [e, eD, eE, view_cons, view_cons, view_cons, ← p.2, ih]
    by_cases h : D.owner p.1.1 = u <;> simp [h]

theorem dprod_purge (u : Tn) (t : List (dprod D E).Op) :
    ((dprod D E).purge u t).map (p1 D E) = D.purge u (t.map (p1 D E)) ∧
    ((dprod D E).purge u t).map (p2 D E) = E.purge u (t.map (p2 D E)) := by
  induction t with
  | nil => exact ⟨rfl, rfl⟩
  | cons p t ih =>
    have hp := p.2
    by_cases h : D.owner p.1.1 = u
    · have h' : E.owner p.1.2 = u := hp ▸ h
      have h0 : (dprod D E).owner p = u := h
      simp only [Design.purge, List.filter_cons, h, h', h0, decide_true, ↓reduceIte,
        List.map_cons] at ih ⊢
      exact ⟨congrArg _ ih.1, congrArg _ ih.2⟩
    · have h' : ¬ E.owner p.1.2 = u := hp ▸ h
      have h0 : ¬ (dprod D E).owner p = u := h
      simp only [Design.purge, List.filter_cons, h, h', h0, decide_false,
        List.map_cons] at ih ⊢
      exact ih

/-- **The synchronous product of noninterfering designs is noninterfering**
(timing included). -/
theorem dprod_ni (s : D.St) (s' : E.St) (hD : NI .included D s) (hE : NI .included E s') :
    NI .included (dprod D E) (s, s') := by
  intro u t
  have a := hD u (t.map (p1 D E))
  have b := hE u (t.map (p2 D E))
  rw [map_mask_incl, map_mask_incl] at a b ⊢
  obtain ⟨q1, q2⟩ := dprod_purge D E u t
  rw [dprod_view, dprod_view, q1, q2, ← a, ← b]

theorem lrel_zip {P Q S : Nat × Cost R → Nat × Cost R → Prop}
    (h : ∀ a a' b b', P a a' → Q b b' → S (comb a b) (comb a' b')) :
    ∀ {l1 l1' l2 l2'}, LRel P l1 l1' → LRel Q l2 l2' →
      LRel S (List.zipWith comb l1 l2) (List.zipWith comb l1' l2')
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons _ _, .nil => .nil
  | _, _, _, _, .cons ha r1, .cons hb r2 => .cons (h _ _ _ _ ha hb) (lrel_zip h r1 r2)

end

/-- **Price additivity**: the product provides the product at the sum of the
per-channel prices. -/
theorem dprod_provides (D1 D2 E1 E2 : Design R Tn) (d1 : D1.St) (d2 : D2.St) (e1 : E1.St) (e2 : E2.St)
    (π1 π2 : Cost R) (h1 : Provides D1 E1 d1 e1 π1) (h2 : Provides D2 E2 d2 e2 π2) :
    Provides (dprod D1 D2) (dprod E1 E2) (d1, d2) (e1, e2) (π1 + π2) := by
  obtain ⟨tr1, ht1, hv1⟩ := h1
  obtain ⟨tr2, ht2, hv2⟩ := h2
  refine ⟨fun p => ⟨(tr1 p.1.1, tr2 p.1.2), by rw [ht1, ht2]; exact p.2⟩, fun p => ht1 _, fun u t => ?_⟩
  rw [dprod_view, dprod_view, List.map_map, List.map_map]
  have q1 : (p1 D1 D2 ∘ fun p : (dprod E1 E2).Op =>
      (⟨(tr1 p.1.1, tr2 p.1.2), by rw [ht1, ht2]; exact p.2⟩ : (dprod D1 D2).Op)) = tr1 ∘ p1 E1 E2 := rfl
  have q2 : (p2 D1 D2 ∘ fun p : (dprod E1 E2).Op =>
      (⟨(tr1 p.1.1, tr2 p.1.2), by rw [ht1, ht2]; exact p.2⟩ : (dprod D1 D2).Op)) = tr2 ∘ p2 E1 E2 := rfl
  rw [q1, q2, ← List.map_map, ← List.map_map]
  refine lrel_zip (fun a a' b b' ha hb => ⟨?_, fun r => ?_⟩) (hv1 u _) (hv2 u _)
  · simp only [comb, ha.1, hb.1]
  · have x := ha.2 r; have y := hb.2 r
    simp only [comb, Cost.add_get] at x y ⊢; omega

/-- Reflexivity: every design provides itself at price `0`. -/
theorem provides_refl (D : Design R Tn) (s : D.St) : Provides D D s s 0 := by
  refine ⟨id, fun _ => rfl, fun u t => ?_⟩
  rw [List.map_id]
  generalize view u (D.run t s) = l
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons ⟨rfl, fun r => by simp⟩ ih

end FormLang.Tenancy.Joint
