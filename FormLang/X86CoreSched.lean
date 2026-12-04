import FormLang.X86Stlb

/-!
# Per-core STLB under core scheduling

Software cannot way-partition a real STLB. What a kernel *can* do is decide which tenants
share a core's STLB and what happens at a world switch. This file models one shared
LRU STLB per core (`NS` sets, `W` ways, tags `(tenant, vpn)`, so PCIDs never hit each
other's entries) and the kernel's choices:

* `enter u`: `u`'s time slice starts on core `pin u`. With `fl = true` the kernel flushes
  that core's STLB (`INVPCID` all-context); with `fl = false` it only switches PCID.
* `acc u v`: `u` touches page `v` on its core: hit or miss (a page walk).
* `WF`: **core scheduling, no SMT sharing**: on each core, every access belongs to the
  tenant whose slice is current (the last `enter` on that core). Concurrent sibling
  threads of different tenants are exactly the traces that violate this.

Results:
* `pinned_ni`: if no two tenants share a core (`pin` injective), NI holds with timing
  included, for every trace and with or without flushing.
* `flush_ni`: with flush-on-enter, NI holds with timing included for every `WF` trace,
  from any start state, even when tenants time-share a core.
* `pcid_switch_leaks`: PCID switch alone (no flush) leaks across time slices: a `WF`
  trace where another tenant's slice evicts `u`'s entry.
* `smt_leaks`: with flushing, a non-`WF` trace (two tenants interleaved on one core with no
  switch, i.e. SMT siblings sharing the STLB) leaks.

So the residual channel needs either (a) two tenants on one core's STLB with no flush
between their slices, or (b) two tenants running concurrently on SMT siblings of one core.
The cost of `enter` is constant (`swFlush`/`swNoFlush`), so the switch itself is not a
channel; the flush's later refills are paid by `u` inside its own slice.

Limit: a standalone component; `X86Ni.ustep`'s first-level TLB stays per-PCID
direct-mapped and is not composed with this STLB.
-/

namespace FormLang.X86.CoreSched
open FormLang FormLang.Tenancy FormLang.X86 FormLang.X86.Ni FormLang.X86.Stlb

variable {Tn : Type} [DecidableEq Tn]

inductive SOp (Tn : Type) | enter (u : Tn) | acc (u : Tn) (v : Nat)

def SOp.who : SOp Tn → Tn | .enter u => u | .acc u _ => u

def swFlush : Cost Res := cv 1 0 0 0 1 0 0 0
def swNoFlush : Cost Res := cv 1 0 0 0 0 0 0 0

/-- Per-core STLB state: `core → set → entries`. -/
abbrev CS (Tn : Type) := Nat → Nat → List (Tn × Nat)

def cupd (s : CS Tn) (c : Nat) (x : Nat → List (Tn × Nat)) : CS Tn := fun d => if d = c then x else s d

def cstep (NS W : Nat) (fl : Bool) (pin : Tn → Nat) : SOp Tn → CS Tn → CS Tn × Nat × Cost Res
  | .enter u, s => (if fl then cupd s (pin u) (fun _ => []) else s, 0, if fl then swFlush else swNoFlush)
  | .acc u v, s => let r := lru W (s (pin u) (v % NS)) (u, v)
      (cupd s (pin u) (fun j => if j = v % NS then r.1 else s (pin u) j), ev r.2)

abbrev DCore (NS W : Nat) (fl : Bool) (pin : Tn → Nat) : Design Res Tn where
  Op := SOp Tn
  St := CS Tn
  owner o := o.who
  step := cstep NS W fl pin

/-- Core scheduling: an access runs only in its tenant's current slice on its core. -/
def WFc (pin : Tn → Nat) : (Nat → Option Tn) → List (SOp Tn) → Prop
  | _, [] => True
  | cur, .enter u :: t => WFc pin (fun c => if c = pin u then some u else cur c) t
  | cur, .acc u _ :: t => cur (pin u) = some u ∧ WFc pin cur t

def WF (pin : Tn → Nat) (t : List (SOp Tn)) : Prop := WFc pin (fun _ => none) t

theorem cupd_same (s : CS Tn) (c : Nat) (x : Nat → List (Tn × Nat)) : cupd s c x c = x := by
  simp [cupd]
theorem cupd_other (s : CS Tn) (c d : Nat) (x : Nat → List (Tn × Nat)) (h : d ≠ c) :
    cupd s c x d = s d := by simp [cupd, h]

section
variable (NS W : Nat) (fl : Bool) (pin : Tn → Nat)

theorem purge_cons_own (u : Tn) (o : SOp Tn) (t : List (SOp Tn)) (h : o.who = u) :
    (DCore NS W fl pin).purge u (o :: t) = o :: (DCore NS W fl pin).purge u t := by
  simp [Design.purge, h]

theorem purge_cons_other (u : Tn) (o : SOp Tn) (t : List (SOp Tn)) (h : o.who ≠ u) :
    (DCore NS W fl pin).purge u (o :: t) = (DCore NS W fl pin).purge u t := by
  simp [Design.purge, h]

theorem run_cons (o : SOp Tn) (t : List (SOp Tn)) (s : CS Tn) :
    (DCore NS W fl pin).run (o :: t) s =
      (o.who, (cstep NS W fl pin o s).2) :: (DCore NS W fl pin).run t (cstep NS W fl pin o s).1 := rfl

/-- The core-`pin u` slices of two states agree whenever the predicate holds. -/
theorem gen (u : Tn) (I : (Nat → Option Tn) → CS Tn → CS Tn → Prop)
    (hI : ∀ cur s1 s2, I cur s1 s2 → cur (pin u) = some u → s1 (pin u) = s2 (pin u))
    (hown : ∀ cur s1 s2 o, I cur s1 s2 → o.who = u →
      (match o with | .acc w _ => cur (pin w) = some w | .enter _ => True) →
      I (match o with | .enter w => fun c => if c = pin w then some w else cur c | .acc _ _ => cur)
        (cstep NS W fl pin o s1).1 (cstep NS W fl pin o s2).1)
    (hoth : ∀ cur s1 s2 o, I cur s1 s2 → o.who ≠ u →
      (match o with | .acc w _ => cur (pin w) = some w | .enter _ => True) →
      I (match o with | .enter w => fun c => if c = pin w then some w else cur c | .acc _ _ => cur)
        (cstep NS W fl pin o s1).1 s2) :
    ∀ t cur s1 s2, WFc pin cur t → I cur s1 s2 →
      view u ((DCore NS W fl pin).run t s1) = view u ((DCore NS W fl pin).run ((DCore NS W fl pin).purge u t) s2)
  | [], _, _, _, _, _ => rfl
  | o :: t, cur, s1, s2, hw, hi => by
    by_cases hv : o.who = u
    · rw [purge_cons_own NS W fl pin u o t hv, run_cons, run_cons, view_cons, view_cons]
      simp only [hv, if_true]
      cases o with
      | enter w =>
        congr 1
        exact gen u I hI hown hoth t _ _ _ hw (hown cur s1 s2 (.enter w) hi hv trivial)
      | acc w v =>
        have hw' : w = u := hv
        subst hw'
        have e := hI cur s1 s2 hi hw.1
        congr 1
        · simp only [cstep, e]
        · exact gen w I hI hown hoth t _ _ _ hw.2 (hown cur s1 s2 (.acc w v) hi hv hw.1)
    · rw [purge_cons_other NS W fl pin u o t hv, run_cons, view_cons]
      simp only [hv, if_false]
      cases o with
      | enter w => exact gen u I hI hown hoth t _ _ _ hw (hoth cur s1 s2 (.enter w) hi hv trivial)
      | acc w v => exact gen u I hI hown hoth t _ _ _ hw.2 (hoth cur s1 s2 (.acc w v) hi hv hw.1)

/-- **Flush on every world switch + core scheduling ⇒ NI** (timing included), for
every well-formed trace, from any start state. -/
theorem flush_ni (u : Tn) (t : List (SOp Tn)) (hw : WF pin t) (s : CS Tn) :
    view u ((DCore NS W true pin).run t s) = view u ((DCore NS W true pin).run ((DCore NS W true pin).purge u t) s) := by
  refine gen NS W true pin u (fun cur s1 s2 => cur (pin u) = some u → s1 (pin u) = s2 (pin u))
    (fun _ _ _ h => h) ?_ ?_ t _ s s hw (fun h => by simp at h)
  · intro cur s1 s2 o hi hv ho hc
    cases o with
    | enter w =>
      have : w = u := hv
      subst this
      simp [cstep, cupd]
    | acc w v =>
      have : w = u := hv
      subst this
      simp only [cstep, cupd, if_true]
      rw [hi hc]
  · intro cur s1 s2 o hi hv ho hc
    cases o with
    | enter w =>
      have hw : w ≠ u := hv
      by_cases hp : pin u = pin w
      · simp [hp, hw] at hc
      · simp only [hp, if_false] at hc
        simp only [cstep, if_true, cupd, hp, if_false]
        exact hi hc
    | acc w v =>
      have hw : w ≠ u := hv
      by_cases hp : pin u = pin w
      · simp only at hc ho; rw [hp, ho] at hc; exact absurd (Option.some.inj hc) hw
      · simp only [cstep, cupd, hp, if_false]; exact hi hc

/-- **Dedicated cores ⇒ NI** (timing included) for every trace, flush or not. -/
theorem pinned_ni (hpin : ∀ v w, pin v = pin w → v = w) (u : Tn) (t : List (SOp Tn)) (s : CS Tn) :
    view u ((DCore NS W fl pin).run t s) = view u ((DCore NS W fl pin).run ((DCore NS W fl pin).purge u t) s) := by
  have g : ∀ t (s1 s2 : CS Tn), s1 (pin u) = s2 (pin u) →
      view u ((DCore NS W fl pin).run t s1) = view u ((DCore NS W fl pin).run ((DCore NS W fl pin).purge u t) s2) := by
    intro t
    induction t with
    | nil => intros; rfl
    | cons o t ih =>
      intro s1 s2 h
      by_cases hv : o.who = u
      · rw [purge_cons_own NS W fl pin u o t hv, run_cons, run_cons, view_cons, view_cons]
        simp only [hv, if_true]
        cases o with
        | enter w =>
          have : w = u := hv
          subst this
          congr 1
          apply ih
          cases fl <;> simp [cstep, cupd, h]
        | acc w v =>
          have : w = u := hv
          subst this
          congr 1
          · simp only [cstep, h]
          · apply ih; simp only [cstep, cupd, if_true, h]
      · rw [purge_cons_other NS W fl pin u o t hv, run_cons, view_cons]
        simp only [hv, if_false]
        apply ih
        have hp : pin u ≠ pin o.who := fun e => hv (hpin _ _ e).symm
        cases o with
        | enter w => simp only [SOp.who] at hp; cases fl <;> simp [cstep, cupd, hp, h]
        | acc w v => simp only [SOp.who] at hp; simp only [cstep, cupd, hp, if_false]; exact h
  exact g t s s rfl

/-- `NI` in the design sense for dedicated cores. -/
theorem pinned_NI (hpin : ∀ v w, pin v = pin w → v = w) (s : CS Tn) :
    NI .included (DCore NS W fl pin) s := by
  intro u t
  rw [map_mask_incl, map_mask_incl]
  exact pinned_ni NS W fl pin hpin u t s
end

/-- **PCID switch alone leaks** across time slices on a shared core (one set, two ways),
even under core scheduling. -/
theorem pcid_switch_leaks :
    let t : List (SOp Bool) := [.enter true, .acc true 0, .enter false, .acc false 1, .acc false 2,
      .enter true, .acc true 0]
    WF (fun _ => 0) t ∧
    (view true ((DCore 1 2 false (fun _ => 0)).run t (fun _ _ => []))).map Prod.fst ≠
      (view true ((DCore 1 2 false (fun _ => 0)).run ((DCore 1 2 false (fun _ => 0)).purge true t)
        (fun _ _ => []))).map Prod.fst := by
  refine ⟨by simp [WF, WFc], by decide⟩

/-- **SMT sharing leaks even with flushing**: two tenants interleaved on one core's
STLB with no switch (a non-`WF` trace). -/
theorem smt_leaks :
    let t : List (SOp Bool) := [.enter true, .acc true 0, .acc false 1, .acc false 2, .acc true 0]
    ¬ WF (fun _ => 0) t ∧
    (view true ((DCore 1 2 true (fun _ => 0)).run t (fun _ _ => []))).map Prod.fst ≠
      (view true ((DCore 1 2 true (fun _ => 0)).run ((DCore 1 2 true (fun _ => 0)).purge true t)
        (fun _ _ => []))).map Prod.fst := by
  refine ⟨by simp [WF, WFc], by decide⟩

end FormLang.X86.CoreSched
