import FormLang.X86CoreSched

/-!
# Any replacement policy, including tree pseudo-LRU

`X86CoreSched` proves its NI results for true LRU. Real STLBs use pseudo-LRU. Here the
per-core STLB is parameterized by an arbitrary per-set replacement policy `Pol`
(state, empty set, access), and the same results are proved for every policy:

* `pinned_ni` / `pinned_NI`: dedicated cores ⇒ NI (timing included), any trace.
* `flush_ni`: flush on every switch + core scheduling (`CoreSched.WF`) ⇒ NI.

`plru4`: 4-way tree pseudo-LRU (three direction bits, as on Intel parts).
`plru_hit_again` (a repeated access hits), and the residuals for PLRU:
`plru_pcid_switch_leaks` (no flush between slices leaks), `plru_smt_leaks` (SMT sharing
leaks even with flush). `lruPol` packages true LRU as a policy.
-/

namespace FormLang.X86.Plru
open FormLang FormLang.Tenancy FormLang.X86 FormLang.X86.Ni FormLang.X86.Stlb
open FormLang.X86.CoreSched (SOp WFc WF swFlush swNoFlush)

variable {Tn : Type} [DecidableEq Tn]

/-- A replacement policy for one set: state, empty set, and an access returning the new
state and whether it hit. -/
structure Pol (α : Type) where
  S : Type
  empty : S
  acc : S → α → S × Bool

variable (p : Pol (Tn × Nat))

/-- Per-core STLB state: `core → set → entries`. -/
abbrev CS := Nat → Nat → p.S

def cupd {p : Pol (Tn × Nat)} (s : CS p) (c : Nat) (x : Nat → p.S) : CS p := fun d => if d = c then x else s d

def cstep (NS : Nat) (fl : Bool) (pin : Tn → Nat) : SOp Tn → CS p → CS p × Nat × Cost Res
  | .enter u, s => (if fl then cupd s (pin u) (fun _ => p.empty) else s, 0, if fl then swFlush else swNoFlush)
  | .acc u v, s => let r := p.acc (s (pin u) (v % NS)) (u, v)
      (cupd s (pin u) (fun j => if j = v % NS then r.1 else s (pin u) j), ev r.2)

abbrev DCore (NS : Nat) (fl : Bool) (pin : Tn → Nat) : Design Res Tn where
  Op := SOp Tn
  St := CS p
  owner o := o.who
  step := cstep p NS fl pin

theorem cupd_same {p : Pol (Tn × Nat)} (s : CS p) (c : Nat) (x : Nat → p.S) : cupd s c x c = x := by
  simp [cupd]
theorem cupd_other {p : Pol (Tn × Nat)} (s : CS p) (c d : Nat) (x : Nat → p.S) (h : d ≠ c) :
    cupd s c x d = s d := by simp [cupd, h]

section
variable (NS : Nat) (fl : Bool) (pin : Tn → Nat)

theorem purge_cons_own (u : Tn) (o : SOp Tn) (t : List (SOp Tn)) (h : o.who = u) :
    (DCore p NS fl pin).purge u (o :: t) = o :: (DCore p NS fl pin).purge u t := by
  simp [Design.purge, h]

theorem purge_cons_other (u : Tn) (o : SOp Tn) (t : List (SOp Tn)) (h : o.who ≠ u) :
    (DCore p NS fl pin).purge u (o :: t) = (DCore p NS fl pin).purge u t := by
  simp [Design.purge, h]

theorem run_cons (o : SOp Tn) (t : List (SOp Tn)) (s : CS p) :
    (DCore p NS fl pin).run (o :: t) s =
      (o.who, (cstep p NS fl pin o s).2) :: (DCore p NS fl pin).run t (cstep p NS fl pin o s).1 := rfl

/-- The core-`pin u` slices of two states agree whenever the predicate holds. -/
theorem gen (u : Tn) (I : (Nat → Option Tn) → CS p → CS p → Prop)
    (hI : ∀ cur s1 s2, I cur s1 s2 → cur (pin u) = some u → s1 (pin u) = s2 (pin u))
    (hown : ∀ cur s1 s2 o, I cur s1 s2 → o.who = u →
      (match o with | .acc w _ => cur (pin w) = some w | .enter _ => True) →
      I (match o with | .enter w => fun c => if c = pin w then some w else cur c | .acc _ _ => cur)
        (cstep p NS fl pin o s1).1 (cstep p NS fl pin o s2).1)
    (hoth : ∀ cur s1 s2 o, I cur s1 s2 → o.who ≠ u →
      (match o with | .acc w _ => cur (pin w) = some w | .enter _ => True) →
      I (match o with | .enter w => fun c => if c = pin w then some w else cur c | .acc _ _ => cur)
        (cstep p NS fl pin o s1).1 s2) :
    ∀ t cur s1 s2, WFc pin cur t → I cur s1 s2 →
      view u ((DCore p NS fl pin).run t s1) = view u ((DCore p NS fl pin).run ((DCore p NS fl pin).purge u t) s2)
  | [], _, _, _, _, _ => rfl
  | o :: t, cur, s1, s2, hw, hi => by
    by_cases hv : o.who = u
    · rw [purge_cons_own p NS fl pin u o t hv, run_cons, run_cons, view_cons, view_cons]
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
    · rw [purge_cons_other p NS fl pin u o t hv, run_cons, view_cons]
      simp only [hv, if_false]
      cases o with
      | enter w => exact gen u I hI hown hoth t _ _ _ hw (hoth cur s1 s2 (.enter w) hi hv trivial)
      | acc w v => exact gen u I hI hown hoth t _ _ _ hw.2 (hoth cur s1 s2 (.acc w v) hi hv hw.1)

/-- **Flush on every world switch + core scheduling ⇒ NI** (timing included), for
every well-formed trace, from any start state. -/
theorem flush_ni (u : Tn) (t : List (SOp Tn)) (hw : WF pin t) (s : CS p) :
    view u ((DCore p NS true pin).run t s) = view u ((DCore p NS true pin).run ((DCore p NS true pin).purge u t) s) := by
  refine gen p NS true pin u (fun cur s1 s2 => cur (pin u) = some u → s1 (pin u) = s2 (pin u))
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
theorem pinned_ni (hpin : ∀ v w, pin v = pin w → v = w) (u : Tn) (t : List (SOp Tn)) (s : CS p) :
    view u ((DCore p NS fl pin).run t s) = view u ((DCore p NS fl pin).run ((DCore p NS fl pin).purge u t) s) := by
  have g : ∀ t (s1 s2 : CS p), s1 (pin u) = s2 (pin u) →
      view u ((DCore p NS fl pin).run t s1) = view u ((DCore p NS fl pin).run ((DCore p NS fl pin).purge u t) s2) := by
    intro t
    induction t with
    | nil => intros; rfl
    | cons o t ih =>
      intro s1 s2 h
      by_cases hv : o.who = u
      · rw [purge_cons_own p NS fl pin u o t hv, run_cons, run_cons, view_cons, view_cons]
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
      · rw [purge_cons_other p NS fl pin u o t hv, run_cons, view_cons]
        simp only [hv, if_false]
        apply ih
        have hp : pin u ≠ pin o.who := fun e => hv (hpin _ _ e).symm
        cases o with
        | enter w => simp only [SOp.who] at hp; cases fl <;> simp [cstep, cupd, hp, h]
        | acc w v => simp only [SOp.who] at hp; simp only [cstep, cupd, hp, if_false]; exact h
  exact g t s s rfl

/-- `NI` in the design sense for dedicated cores. -/
theorem pinned_NI (hpin : ∀ v w, pin v = pin w → v = w) (s : CS p) :
    NI .included (DCore p NS fl pin) s := by
  intro u t
  rw [map_mask_incl, map_mask_incl]
  exact pinned_ni p NS fl pin hpin u t s
end


/-! ## Tree pseudo-LRU, 4 ways -/

/-- Tree-PLRU set: four ways and three direction bits (`b0`: next victim on the right
half; `b1`/`b2`: next victim is the right way of the left/right pair). -/
structure PS (α : Type) where
  w0 : Option α
  w1 : Option α
  w2 : Option α
  w3 : Option α
  b0 : Bool
  b1 : Bool
  b2 : Bool

def PS.get {α : Type} (s : PS α) : Nat → Option α
  | 0 => s.w0 | 1 => s.w1 | 2 => s.w2 | _ => s.w3

def PS.put {α : Type} (s : PS α) (i : Nat) (x : α) : PS α :=
  match i with
  | 0 => { s with w0 := some x } | 1 => { s with w1 := some x }
  | 2 => { s with w2 := some x } | _ => { s with w3 := some x }

/-- Point the tree away from way `i`. -/
def PS.touch {α : Type} (s : PS α) (i : Nat) : PS α :=
  if i < 2 then { s with b0 := true, b1 := decide (i = 0) } else { s with b0 := false, b2 := decide (i = 2) }

def PS.victim {α : Type} (s : PS α) : Nat :=
  if s.b0 then (if s.b2 then 3 else 2) else (if s.b1 then 1 else 0)

def PS.find {α : Type} [DecidableEq α] (s : PS α) (x : α) : Option Nat :=
  if s.w0 = some x then some 0 else if s.w1 = some x then some 1
  else if s.w2 = some x then some 2 else if s.w3 = some x then some 3 else none

def plruAcc {α : Type} [DecidableEq α] (s : PS α) (x : α) : PS α × Bool :=
  match s.find x with
  | some i => (s.touch i, true)
  | none => ((s.put s.victim x).touch s.victim, false)

def plru4 (α : Type) [DecidableEq α] : Pol α := ⟨PS α, ⟨none, none, none, none, false, false, false⟩, plruAcc⟩

def lruPol (α : Type) [DecidableEq α] (W : Nat) : Pol α := ⟨List α, [], lru W⟩

theorem plru_hit_again {α : Type} [DecidableEq α] (s : PS α) (x : α) :
    (plruAcc (plruAcc s x).1 x).2 = true := by
  unfold plruAcc
  cases h : s.find x with
  | some i =>
    simp only
    have : (s.touch i).find x = some i ∨ ∃ j, (s.touch i).find x = some j := by
      right
      unfold PS.find PS.touch at *
      split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
        (try cases h) <;> split <;> simp_all
    obtain ⟨j, hj⟩ := this.elim (fun e => ⟨i, e⟩) id
    simp [hj]
  | none =>
    simp only
    have : ((s.put s.victim x).touch s.victim).find x ≠ none := by
      obtain ⟨w0, w1, w2, w3, b0, b1, b2⟩ := s
      cases b0 <;> cases b1 <;> cases b2 <;>
        simp [PS.find, PS.touch, PS.put, PS.victim] <;> (repeat' split) <;> simp
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp this
    simp [hj]

def T : Bool × Nat := (true, 0)

/-- **PLRU, PCID switch only: leaks** (one set, 4 ways): `false` fills four pages in
its slice and evicts `true`'s entry. -/
theorem plru_pcid_switch_leaks :
    let t : List (SOp Bool) := [.enter true, .acc true 0, .enter false, .acc false 1, .acc false 2,
      .acc false 3, .acc false 4, .enter true, .acc true 0]
    WF (fun _ => 0) t ∧
    (view true ((DCore (plru4 _) 1 false (fun _ => 0)).run t (fun _ _ => (plru4 _).empty))).map Prod.fst ≠
      (view true ((DCore (plru4 _) 1 false (fun _ => 0)).run ((DCore (plru4 _) 1 false (fun _ => 0)).purge true t)
        (fun _ _ => (plru4 _).empty))).map Prod.fst := by
  refine ⟨by simp [WF, WFc], by decide⟩

/-- **PLRU, SMT sharing: leaks even with flush.** -/
theorem plru_smt_leaks :
    let t : List (SOp Bool) := [.enter true, .acc true 0, .acc false 1, .acc false 2, .acc false 3,
      .acc false 4, .acc true 0]
    ¬ WF (fun _ => 0) t ∧
    (view true ((DCore (plru4 _) 1 true (fun _ => 0)).run t (fun _ _ => (plru4 _).empty))).map Prod.fst ≠
      (view true ((DCore (plru4 _) 1 true (fun _ => 0)).run ((DCore (plru4 _) 1 true (fun _ => 0)).purge true t)
        (fun _ _ => (plru4 _).empty))).map Prod.fst := by
  refine ⟨by simp [WF, WFc], by decide⟩

end FormLang.X86.Plru
