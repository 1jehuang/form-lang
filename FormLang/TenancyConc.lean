/-!
# True concurrency, coherence and bus contention

Cores run in lock-step rounds: a round is a list of accesses issued by distinct
tenants in the same cycle (serialized in list order for the state update). Each
tenant is pinned to a core with a private L1; the LLC is shared. A store invalidates
the line in every other L1 (write-invalidate coherence). Without time-division of the
memory bus (`tdma = false`) every access pays one cycle of contention per other
request in the same round.

* `contention_leaks`: core scheduling plus LLC coloring is not enough under true
  concurrency: bus contention leaks the co-runner's activity.
* `coherence_leaks`: a line shared between tenants (side-door `share`) leaks through
  coherence invalidations, even with TDMA.
* `tdma_ni`: core scheduling (injective pinning) + LLC coloring + TDMA bus + no
  shared lines is noninterfering, timing included, from every well-formed state.
  Price: no switch code; the bus cost is bandwidth (each tenant's slot), not
  instructions.
-/

namespace FormLang.Tenancy.Conc

inductive A | ld (a : Nat) | st (a : Nat)
deriving DecidableEq

def A.addr : A → Nat | .ld a => a | .st a => a
def A.isSt : A → Bool | .ld _ => false | .st _ => true

structure C where
  l1miss : Nat
  llcmiss : Nat
  bus : Nat
deriving DecidableEq

structure S where
  l1 : Nat → Option Nat
  llc : Nat → Option Nat

variable {Tn : Type} [DecidableEq Tn] (n : Nat) (own : Nat → Tn) (pin : Tn → Nat) (sh : Nat → Bool)

def step (u : Tn) (x : A) (s : S) : S × Nat × Nat :=
  if own x.addr = u ∨ sh x.addr = true then
    (⟨fun c => if c = pin u then some x.addr
        else if x.isSt ∧ s.l1 c = some x.addr then none else s.l1 c,
      fun j => if j = x.addr % n then some x.addr else s.llc j⟩,
     if s.l1 (pin u) = some x.addr then 0 else 1,
     if s.l1 (pin u) = some x.addr ∨ s.llc (x.addr % n) = some x.addr then 0 else 1)
  else (s, 0, 0)

/-- Process a round; `k` is the number of requests in the round. Costs are reported
for tenant `u` only. -/
def round (tdma : Bool) (u : Tn) (k : Nat) : List (Tn × A) → S → S × List C
  | [], s => (s, [])
  | (v, x) :: r, s =>
    let p := step n own pin sh v x s
    let q := round tdma u k r p.1
    (q.1, (if v = u then [⟨p.2.1, p.2.2, if tdma then 0 else k - 1⟩] else []) ++ q.2)

def obs (tdma : Bool) (u : Tn) : List (List (Tn × A)) → S → List (List C)
  | [], _ => []
  | r :: t, s => let q := round n own pin sh tdma u r.length r s
    q.2 :: obs tdma u t q.1

def purge (u : Tn) (t : List (List (Tn × A))) : List (List (Tn × A)) :=
  t.map (List.filter fun p => decide (p.1 = u))

/-- Each core's L1 only holds lines owned by the tenant pinned there. -/
def Inv (s : S) : Prop := ∀ w b, s.l1 (pin w) = some b → own b = w

def NI (tdma : Bool) : Prop :=
  ∀ u t s, Inv own pin s → obs n own pin sh tdma u t s = obs n own pin sh tdma u (purge u t) s

def s0 : S := ⟨fun _ => none, fun _ => none⟩

/-- **Bus contention leaks** despite core scheduling (tenants on cores 0 and 1) and
LLC coloring (2 sets, tenant `true` owns even addresses). -/
theorem contention_leaks :
    ¬ NI 2 (fun a => decide (a % 2 = 0)) (fun u => if u then 0 else 1) (fun _ => false) false := by
  intro h
  have := h false [[(false, .ld 1), (true, .ld 0)]] s0 (fun _ _ e => by simp [s0] at e)
  revert this; decide

/-- **Coherence leaks shared lines**, even with TDMA and core scheduling: line 0 is
shared (side-door `share`), the other tenant's store invalidates it in our L1. -/
theorem coherence_leaks :
    ¬ ∀ u t (s : S), obs 1 (fun a => decide (a = 0)) (fun u : Bool => if u then 0 else 1)
      (fun a => decide (a = 0)) true u t s =
      obs 1 (fun a => decide (a = 0)) (fun u : Bool => if u then 0 else 1)
      (fun a => decide (a = 0)) true u (purge u t) s := by
  intro h
  have := h false [[(false, .ld 0)], [(true, .st 0)], [(false, .ld 0)]] s0
  revert this; decide

section
variable (hpin : ∀ v w, pin v = pin w → v = w) (hsh : ∀ a, sh a = false) (col : Nat → Tn) (hcol : ∀ a, own a = col (a % n))

def R (u : Tn) (s s' : S) : Prop := s.l1 (pin u) = s'.l1 (pin u) ∧ ∀ j, col j = u → s.llc j = s'.llc j

include hsh hpin in
theorem inv_step (v : Tn) (x : A) (s : S) (hi : Inv own pin s) : Inv own pin (step n own pin sh v x s).1 := by
  intro w b h
  unfold step at h; split at h
  · rename_i ho; simp only [hsh, Bool.false_eq_true, or_false] at ho
    simp only at h; split at h
    · rename_i hc; have := hpin _ _ hc; subst this; cases h; exact ho
    · split at h
      · cases h
      · exact hi w b h
  · exact hi w b h

include hsh hpin hcol in
theorem other_step (u v : Tn) (huv : v ≠ u) (x : A) (s : S) (hi : Inv own pin s) :
    R pin col u (step n own pin sh v x s).1 s ∧ (step n own pin sh v x s).2 = ((step n own pin sh v x s).2) := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · unfold step; split
    · rename_i ho; simp only [hsh, Bool.false_eq_true, or_false] at ho
      simp only
      have h1 : pin u ≠ pin v := fun e => huv (hpin _ _ e).symm
      simp only [h1, ↓reduceIte]
      split
      · rename_i hh; have := hi u _ hh.2; exact absurd (this.symm.trans ho) (Ne.symm huv)
      · rfl
    · rfl
  · intro j hj; unfold step; split
    · rename_i ho; simp only [hsh, Bool.false_eq_true, or_false] at ho
      simp only
      have : j ≠ x.addr % n := fun e => by rw [hcol, ← e, hj] at ho; exact huv ho.symm
      simp [this]
    · rfl

include hsh hpin hcol in
theorem own_step (u : Tn) (x : A) (s s' : S) (hr : R pin col u s s') :
    R pin col u (step n own pin sh u x s).1 (step n own pin sh u x s').1 ∧
    (step n own pin sh u x s).2 = (step n own pin sh u x s').2 := by
  unfold step; simp only [hsh, Bool.false_eq_true, or_false]; by_cases ho : own x.addr = u
  · simp only [ho, ↓reduceIte]
    have hc : col (x.addr % n) = u := (hcol _).symm.trans ho
    refine ⟨⟨by simp, fun j hj => ?_⟩, by rw [hr.1, hr.2 _ hc]⟩
    by_cases e : j = x.addr % n <;> simp [e, hr.2 j hj]
  · simp only [ho, ↓reduceIte]; exact ⟨hr, trivial⟩

include hsh hpin hcol in
theorem round_ni (u : Tn) (k k' : Nat) : ∀ (r : List (Tn × A)) (s s' : S), Inv own pin s → Inv own pin s' →
    R pin col u s s' →
    Inv own pin (round n own pin sh true u k r s).1 ∧
    Inv own pin (round n own pin sh true u k' (r.filter fun p => decide (p.1 = u)) s').1 ∧
    R pin col u (round n own pin sh true u k r s).1 (round n own pin sh true u k' (r.filter fun p => decide (p.1 = u)) s').1 ∧
    (round n own pin sh true u k r s).2 = (round n own pin sh true u k' (r.filter fun p => decide (p.1 = u)) s').2
  | [], _, _, h1, h2, hr => ⟨h1, h2, hr, rfl⟩
  | (v, x) :: r, s, s', h1, h2, hr => by
    by_cases hv : v = u
    · subst hv
      obtain ⟨hr', hc⟩ := own_step n own pin sh hpin hsh col hcol v x s s' hr
      obtain ⟨a, b, c, d⟩ := round_ni v k k' r _ _ (inv_step n own pin sh hpin hsh v x s h1)
        (inv_step n own pin sh hpin hsh v x s' h2) hr'
      simp only [List.filter_cons, decide_true, ↓reduceIte, round]
      exact ⟨a, b, c, by rw [hc, d]⟩
    · obtain ⟨hr', -⟩ := other_step n own pin sh hpin hsh col hcol u v hv x s h1
      obtain ⟨a, b, c, d⟩ := round_ni u k k' r _ s' (inv_step n own pin sh hpin hsh v x s h1) h2
        ⟨hr'.1.trans hr.1, fun j hj => (hr'.2 j hj).trans (hr.2 j hj)⟩
      simp only [List.filter_cons, hv, decide_false, round, ↓reduceIte, List.nil_append]
      exact ⟨a, b, c, d⟩

include hsh hpin hcol in
/-- **Core scheduling + coloring + TDMA, no shared lines: noninterfering.** -/
theorem tdma_ni : NI n own pin sh true := by
  intro u t s hs
  suffices ∀ t (s s' : S), Inv own pin s → Inv own pin s' → R pin col u s s' →
      obs n own pin sh true u t s = obs n own pin sh true u (purge u t) s' from
    this t s s hs hs ⟨rfl, fun _ _ => rfl⟩
  intro t; induction t with
  | nil => intro _ _ _ _ _; rfl
  | cons r t ih =>
    intro s s' h1 h2 hr
    obtain ⟨a, b, c, d⟩ := round_ni n own pin sh hpin hsh col hcol u r.length
      (r.filter fun p => decide (p.1 = u)).length r s s' h1 h2 hr
    simp only [purge, List.map_cons, obs] at ih ⊢
    rw [d, ih _ _ a b c]
end

end FormLang.Tenancy.Conc
