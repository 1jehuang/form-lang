import FormLang.Tenancy

/-!
# One coupled machine: shared state across TLB, cache, page walk, speculation, coherence

Unlike `TenancyJointMachine` (one op drives six *separate* channel states), here every
structure lives in **one state** and they feed each other inside a step:

* a load translates through the PCID-tagged TLB; on a TLB miss the **page walk loads
  the PTE line through the same cache** (and may evict/fill it), then the data line is
  accessed through the cache;
* a **transient (speculative) load** at the masked index `msk u i` runs the same
  translate-and-access path: it touches the TLB and the cache, its result is discarded;
* a **CAS on a shared line** goes through the shared LLC set and the per-core L1 with
  write-invalidate coherence (`l1`), which is visible in its cost.

Results.
* `cas_leaks`: plain noninterference fails: another tenant's CAS invalidates my L1 copy
  (the coherence channel). `pt_leaks`: if page-table lines are not colored to their
  owner, the page walk leaks. These are the counterexamples.
* Minimal fix and stated leakage: page tables colored with their owner (`hpte`), data
  colored (`hcol`), shared lines in uncolored sets (`hshc`), transient loads masked into
  the caller's region (`ok` guard), and the **shared CAS sequence is declassified**:
  `shared_ni`: `obs u t s = obs u (purgeS u t) s`, where `purgeS` keeps every tenant's
  CAS operations. `strict_ni`: on traces without CAS, plain NI with timing included.
* `shared_exact`: the coupled machine's event log is **identical** (results and exact
  costs) to that of the reference where each tenant has a dedicated machine and CAS is
  broadcast to all copies; so `shared_cost_complete`: cost-complete at price `0`.
-/

namespace FormLang.Tenancy.Shared

inductive SRes | instr | cmiss | tmiss | coh
deriving DecidableEq

structure C where
  instr : Nat
  cmiss : Nat
  tmiss : Nat
  coh : Nat
deriving DecidableEq, Repr

def C.toCost (c : C) : Cost SRes :=
  ⟨fun r => match r with | .instr => c.instr | .cmiss => c.cmiss | .tmiss => c.tmiss | .coh => c.coh⟩

structure S (Tn : Type) where
  mem : Nat → Nat
  cache : Nat → Option Nat
  tlb : Nat → Option (Tn × Nat)
  l1 : Nat → Nat → Bool

inductive Op | ld (a : Nat) | st (a v : Nat) | spec (i : Nat) | cas (c e v : Nat)
deriving DecidableEq

def Op.isCas : Op → Bool | .cas .. => true | _ => false

def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

variable {Tn : Type} [DecidableEq Tn] (n : Nat) (own : Nat → Tn) (sh : Nat → Bool)
  (pte : Nat → Nat) (msk : Tn → Nat → Nat) (pin : Tn → Nat)

/-- Translate `a` for `u` (on a TLB miss, walk: load the PTE line through the cache and
fill the TLB), then access the data line through the cache. -/
def acc (u : Tn) (a : Nat) (s : S Tn) : S Tn × C :=
  if s.tlb (a % n) = some (u, a) then
    (⟨s.mem, upd s.cache (a % n) (some a), s.tlb, s.l1⟩,
      ⟨1, if s.cache (a % n) = some a then 0 else 1, 0, 0⟩)
  else
    (⟨s.mem, upd (upd s.cache (pte a % n) (some (pte a))) (a % n) (some a),
        upd s.tlb (a % n) (some (u, a)), s.l1⟩,
      ⟨1, (if s.cache (pte a % n) = some (pte a) then 0 else 1) +
        (if upd s.cache (pte a % n) (some (pte a)) (a % n) = some a then 0 else 1), 1, 0⟩)

/-- Private access check (the kernel's uaccess gate). -/
def ok (u : Tn) (a : Nat) : Bool := !sh a && decide (own a = u)

def nop (s : S Tn) : S Tn × Nat × C := (s, 0, ⟨1, 0, 0, 0⟩)

def step (u : Tn) : Op → S Tn → S Tn × Nat × C
  | .ld a, s => if ok own sh u a then ((acc n pte u a s).1, s.mem a, (acc n pte u a s).2) else nop s
  | .st a v, s => if ok own sh u a then
      ({ (acc n pte u a s).1 with mem := upd s.mem a v }, 0, (acc n pte u a s).2) else nop s
  | .spec i, s => if ok own sh u (msk u i) then ((acc n pte u (msk u i) s).1, 0, ⟨1, 0, 0, 0⟩) else nop s
  | .cas c e v, s => if sh c then
      (⟨upd s.mem c (if s.mem c = e then v else s.mem c), upd s.cache (c % n) (some c), s.tlb,
        fun k l => if l = c then decide (k = pin u) else s.l1 k l⟩, s.mem c,
        ⟨1, if s.l1 (pin u) c || decide (s.cache (c % n) = some c) then 0 else 1, 0,
          if s.l1 (pin u) c then 0 else 1⟩)
      else nop s

def obs (u : Tn) : List (Tn × Op) → S Tn → List (Nat × C)
  | [], _ => []
  | (v, o) :: t, s => let r := step n own sh pte msk pin v o s
    (if v = u then [r.2] else []) ++ obs u t r.1

def purge (u : Tn) (t : List (Tn × Op)) : List (Tn × Op) := t.filter (fun p => p.1 = u)

/-- Purge that keeps every CAS on a shared line (the declassified, public sequence). -/
def purgeS (u : Tn) (t : List (Tn × Op)) : List (Tn × Op) :=
  t.filter (fun p => decide (p.1 = u) || p.2.isCas)

/-! ## Counterexamples -/

/-- **Coherence leaks**: the other tenant's CAS invalidates my L1 copy. -/
theorem cas_leaks :
    ¬ ∀ u t s, obs 2 (fun a => decide (a % 2 = 0)) (fun a => decide (a = 5)) id (fun _ i => i)
      (fun b => if b then 0 else 1) u t s =
      obs 2 (fun a => decide (a % 2 = 0)) (fun a => decide (a = 5)) id (fun _ i => i)
        (fun b => if b then 0 else 1) u (purge u t) s := by
  intro h
  have := h true [(true, .cas 5 0 0), (false, .cas 5 0 0), (true, .cas 5 0 0)]
    ⟨fun _ => 0, fun _ => none, fun _ => none, fun _ _ => false⟩
  revert this; decide

/-- **Uncolored page tables leak** (no CAS at all): both tenants' PTEs sit in line `1`,
owned by tenant `false`; its walk warms the line that my walk then hits. -/
theorem pt_leaks :
    ¬ ∀ u t s, obs 2 (fun a => decide (a % 2 = 0)) (fun _ => false) (fun _ => 1) (fun _ i => i)
      (fun _ => 0) u t s =
      obs 2 (fun a => decide (a % 2 = 0)) (fun _ => false) (fun _ => 1) (fun _ i => i)
        (fun _ => 0) u (purge u t) s := by
  intro h
  have := h true [(false, .ld 1), (true, .ld 0)]
    ⟨fun _ => 0, fun _ => none, fun _ => none, fun _ _ => false⟩
  revert this; decide

/-! ## The fix: coloring of data, page tables and shared lines; CAS declassified -/

section Fix
variable (so : Nat → Option Tn)

/-- Low-equivalence for tenant `u`: its colored and the uncolored cache sets, its colored
TLB slots, its private and the shared memory, and the coherence state of shared lines. -/
def R (u : Tn) (s s' : S Tn) : Prop :=
  (∀ j, (so j = some u ∨ so j = none) → s.cache j = s'.cache j) ∧
  (∀ j, so j = some u → s.tlb j = s'.tlb j) ∧
  (∀ a, (sh a = true ∨ own a = u) → s.mem a = s'.mem a) ∧
  (∀ k c, sh c = true → s.l1 k c = s'.l1 k c)

theorem R_refl (u : Tn) (s : S Tn) : R own sh so u s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

variable {own sh so}

theorem acc_sc {u : Tn} {a : Nat} {s s' : S Tn} (h1 : so (a % n) = some u)
    (h2 : so (pte a % n) = some u) (hR : R own sh so u s s') :
    R own sh so u (acc n pte u a s).1 (acc n pte u a s').1 ∧
      (acc n pte u a s).2 = (acc n pte u a s').2 := by
  obtain ⟨hc, ht, hm, hl⟩ := hR
  have ec := hc _ (Or.inl h1); have ep := hc _ (Or.inl h2); have et := ht _ h1
  unfold acc; rw [et, ec, ep]
  split
  · refine ⟨⟨fun j hj => ?_, ht, hm, hl⟩, rfl⟩
    simp only [upd]; split <;> first | rfl | exact hc j hj
  · refine ⟨⟨fun j hj => ?_, fun j hj => ?_, hm, hl⟩, by simp only [upd, ec]; congr⟩
    · simp only [upd]; split <;> first | rfl | (split <;> first | rfl | exact hc j hj)
    · simp only [upd]; split <;> first | rfl | exact ht j hj

theorem acc_lr {u v : Tn} {a : Nat} {s s' : S Tn} (hv : v ≠ u) (h1 : so (a % n) = some v)
    (h2 : so (pte a % n) = some v) (hR : R own sh so u s s') :
    R own sh so u (acc n pte v a s).1 s' := by
  obtain ⟨hc, ht, hm, hl⟩ := hR
  have n1 : ∀ j, (so j = some u ∨ so j = none) → j ≠ a % n := by
    rintro j hj rfl; rcases hj with hj | hj <;> rw [h1] at hj <;> simp_all
  have n2 : ∀ j, (so j = some u ∨ so j = none) → j ≠ pte a % n := by
    rintro j hj rfl; rcases hj with hj | hj <;> rw [h2] at hj <;> simp_all
  unfold acc; split
  · exact ⟨fun j hj => by simp only [upd, if_neg (n1 j hj)]; exact hc j hj, ht, hm, hl⟩
  · refine ⟨fun j hj => ?_, fun j hj => ?_, hm, hl⟩
    · simp only [upd, if_neg (n1 j hj), if_neg (n2 j hj)]; exact hc j hj
    · simp only [upd, if_neg (n1 j (Or.inl hj))]; exact ht j hj

variable (hcol : ∀ a, sh a = false → so (a % n) = some (own a))
  (hpte : ∀ a, sh a = false → so (pte a % n) = some (own a))
  (hshc : ∀ c, sh c = true → so (c % n) = none)
include hcol hpte hshc

theorem ok_col {u : Tn} {a : Nat} (h : ok own sh u a = true) :
    so (a % n) = some u ∧ so (pte a % n) = some u := by
  simp [ok] at h; obtain ⟨h1, h2⟩ := h
  exact ⟨h2 ▸ hcol a h1, h2 ▸ hpte a h1⟩

/-- Unwinding, step consistency: the observer's own steps and every CAS. -/
theorem step_sc {u v : Tn} {o : Op} {s s' : S Tn} (hk : v = u ∨ o.isCas = true)
    (hR : R own sh so u s s') :
    R own sh so u (step n own sh pte msk pin v o s).1 (step n own sh pte msk pin v o s').1 ∧
      (v = u → (step n own sh pte msk pin v o s).2 = (step n own sh pte msk pin v o s').2) := by
  cases o with
  | ld a =>
    simp only [Op.isCas, Bool.false_eq_true, or_false] at hk; subst hk
    by_cases hok : ok own sh v a = true
    · simp only [step, hok, if_true]; obtain ⟨h1, h2⟩ := ok_col n pte hcol hpte hshc hok
      have := acc_sc n pte h1 h2 hR
      have hm : s.mem a = s'.mem a := hR.2.2.1 a (Or.inr (by simp [ok] at hok; exact hok.2))
      exact ⟨this.1, fun _ => by simp only [this.2, hm]⟩
    · simp only [step, hok]; exact ⟨hR, fun _ => rfl⟩
  | st a x =>
    simp only [Op.isCas, Bool.false_eq_true, or_false] at hk; subst hk
    by_cases hok : ok own sh v a = true
    · simp only [step, hok, if_true]; obtain ⟨h1, h2⟩ := ok_col n pte hcol hpte hshc hok
      have := acc_sc n pte h1 h2 hR
      refine ⟨⟨this.1.1, this.1.2.1, fun b hb => ?_, this.1.2.2.2⟩, fun _ => by simp only [this.2]⟩
      simp only [upd]; split <;> first | rfl | exact hR.2.2.1 b hb
    · simp only [step, hok]; exact ⟨hR, fun _ => rfl⟩
  | spec i =>
    simp only [Op.isCas, Bool.false_eq_true, or_false] at hk; subst hk
    by_cases hok : ok own sh v (msk v i) = true
    · simp only [step, hok, if_true]; obtain ⟨h1, h2⟩ := ok_col n pte hcol hpte hshc hok
      exact ⟨(acc_sc n pte h1 h2 hR).1, fun _ => by simp⟩
    · simp only [step, hok]; exact ⟨hR, fun _ => rfl⟩
  | cas c e x =>
    obtain ⟨hc, ht, hm, hl⟩ := hR
    by_cases hsh : sh c = true
    · simp only [step, hsh, if_true]
      have mc := hm c (Or.inl hsh); have cc := hc _ (Or.inr (hshc c hsh))
      have lc := hl (pin v) c hsh
      refine ⟨⟨fun j hj => ?_, ht, fun b hb => ?_, fun k l hl' => ?_⟩, fun _ => ?_⟩
      · simp only [upd]; split <;> first | rfl | exact hc j hj
      · simp only [upd]; split
        · subst_vars; rw [mc]
        · exact hm b hb
      · simp only; split <;> first | rfl | exact hl k l hl'
      · simp only [mc, cc, lc]
    · simp only [step, hsh]; exact ⟨⟨hc, ht, hm, hl⟩, fun _ => rfl⟩

/-- Unwinding, local respect: another tenant's non-CAS step is invisible to `u`. -/
theorem step_lr {u v : Tn} {o : Op} {s s' : S Tn} (hv : v ≠ u) (hk : o.isCas = false)
    (hR : R own sh so u s s') : R own sh so u (step n own sh pte msk pin v o s).1 s' := by
  cases o with
  | ld a =>
    by_cases hok : ok own sh v a = true
    · simp only [step, hok, if_true]; obtain ⟨h1, h2⟩ := ok_col n pte hcol hpte hshc hok
      exact acc_lr n pte hv h1 h2 hR
    · simp only [step, hok]; exact hR
  | st a x =>
    by_cases hok : ok own sh v a = true
    · simp only [step, hok, if_true]; obtain ⟨h1, h2⟩ := ok_col n pte hcol hpte hshc hok
      have := acc_lr n pte hv h1 h2 hR
      refine ⟨this.1, this.2.1, fun b hb => ?_, this.2.2.2⟩
      simp [ok] at hok
      simp only [upd]; split
      · subst_vars; rcases hb with hb | hb
        · simp_all
        · exact absurd (hok.2.symm.trans hb) hv
      · exact hR.2.2.1 b hb
    · simp only [step, hok]; exact hR
  | spec i =>
    by_cases hok : ok own sh v (msk v i) = true
    · simp only [step, hok, if_true]; obtain ⟨h1, h2⟩ := ok_col n pte hcol hpte hshc hok
      exact acc_lr n pte hv h1 h2 hR
    · simp only [step, hok]; exact hR
  | cas => simp [Op.isCas] at hk

theorem obs_R (u : Tn) (t : List (Tn × Op)) (s s' : S Tn) (hR : R own sh so u s s') :
    obs n own sh pte msk pin u t s = obs n own sh pte msk pin u (purgeS u t) s' := by
  induction t generalizing s s' with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, o⟩ := p
    by_cases hk : v = u ∨ o.isCas = true
    · have hf : (decide (v = u) || o.isCas) = true := by
        rcases hk with h | h <;> simp [h]
      simp only [purgeS, List.filter_cons, hf, if_true]
      obtain ⟨h1, h2⟩ := step_sc n pte msk pin hcol hpte hshc hk hR
      simp only [obs]
      congr 1
      · by_cases h : v = u
        · subst h; simp only [if_pos rfl, h2 rfl]
        · simp only [h, if_false]
      · exact ih _ _ h1
    · have hv : ¬ v = u := fun h => hk (Or.inl h)
      have ho : o.isCas = false := by
        cases h : o.isCas
        · rfl
        · exact absurd (Or.inr h) hk
      have hf : (decide (v = u) || o.isCas) = false := by simp [hv, ho]
      have e : purgeS u ((v, o) :: t) = purgeS u t := by
        simp only [purgeS, List.filter_cons, hf]; rfl
      rw [e]
      simp only [obs, hv, if_false, List.nil_append]
      exact ih _ _ (step_lr n pte msk pin hcol hpte hshc hv ho hR)

/-- **Coupled-machine NI with the shared CAS sequence declassified** (timing included). -/
theorem shared_ni (u : Tn) (t : List (Tn × Op)) (s : S Tn) :
    obs n own sh pte msk pin u t s = obs n own sh pte msk pin u (purgeS u t) s :=
  obs_R n pte msk pin hcol hpte hshc u t s s (R_refl own sh so u s)

/-- On CAS-free traces this is plain NI. -/
theorem strict_ni (u : Tn) (t : List (Tn × Op)) (s : S Tn)
    (hc : ∀ p ∈ t, p.2.isCas = false) :
    obs n own sh pte msk pin u t s = obs n own sh pte msk pin u (purge u t) s := by
  rw [shared_ni n pte msk pin hcol hpte hshc u t s]
  congr 1; unfold purgeS purge; apply List.filter_congr
  intro p hp; simp [hc p hp]

end Fix

/-! ## Reference: a dedicated machine per tenant, CAS broadcast to every copy -/

/-- The secure reference: every tenant has its own copy of cache, TLB, walker and L1;
a shared CAS is applied to every copy (the shared line is architecturally shared). -/
def rstep (v : Tn) (o : Op) (σ : Tn → S Tn) : (Tn → S Tn) × Nat × C :=
  (fun w => if w = v ∨ o.isCas = true then (step n own sh pte msk pin v o (σ w)).1 else σ w,
    (step n own sh pte msk pin v o (σ v)).2)

def robs (u : Tn) : List (Tn × Op) → (Tn → S Tn) → List (Nat × C)
  | [], _ => []
  | (v, o) :: t, σ => let r := rstep n own sh pte msk pin v o σ
    (if v = u then [r.2] else []) ++ robs u t r.1

theorem robs_eq (u : Tn) (t : List (Tn × Op)) (σ : Tn → S Tn) :
    robs n own sh pte msk pin u t σ = obs n own sh pte msk pin u (purgeS u t) (σ u) := by
  induction t generalizing σ with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, o⟩ := p
    by_cases hk : u = v ∨ o.isCas = true
    · have hf : (decide (v = u) || o.isCas) = true := by
        rcases hk with h | h <;> simp [h]
      simp only [purgeS, List.filter_cons, hf, if_true]
      simp only [robs, obs, rstep]
      congr 1
      · by_cases h : v = u
        · subst h; simp
        · simp [h]
      · rw [ih]; simp only [purgeS, hk, if_true]
    · have hv : ¬ v = u := fun h => hk (Or.inl h.symm)
      have hf : (decide (v = u) || o.isCas) = false := by
        simp only [hv, decide_false, Bool.false_or]
        cases h : o.isCas
        · rfl
        · exact absurd (Or.inr h) hk
      have e : purgeS u ((v, o) :: t) = purgeS u t := by
        simp only [purgeS, List.filter_cons, hf]; rfl
      rw [e]; simp only [robs, rstep, hv, if_false, List.nil_append]
      rw [ih]; simp only [hk, if_false]

section Exact
variable (so : Nat → Option Tn)
  (hcol : ∀ a, sh a = false → so (a % n) = some (own a))
  (hpte : ∀ a, sh a = false → so (pte a % n) = some (own a))
  (hshc : ∀ c, sh c = true → so (c % n) = none)
include hcol hpte hshc

/-- **Exact cost-completeness**: every tenant's results and per-event costs (instructions,
cache misses, TLB misses, coherence misses) on the one coupled machine are *identical*
to those on its own dedicated machine. The price is `0`, in every resource. -/
theorem shared_exact (u : Tn) (t : List (Tn × Op)) (s : S Tn) :
    obs n own sh pte msk pin u t s = robs n own sh pte msk pin u t (fun _ => s) := by
  rw [robs_eq]; exact shared_ni n pte msk pin hcol hpte hshc u t s

/-- Cost form: the tenant's total cost on the coupled machine equals that on its dedicated
machine (price `0`), resource by resource. -/
theorem shared_cost_complete (u : Tn) (t : List (Tn × Op)) (s : S Tn) (r : SRes) :
    ((obs n own sh pte msk pin u t s).map (fun e => e.2.toCost.get r)).sum =
      ((robs n own sh pte msk pin u t (fun _ => s)).map (fun e => e.2.toCost.get r)).sum := by
  rw [shared_exact n own sh pte msk pin so hcol hpte hshc]

end Exact

/-- The fix's coloring hypotheses are satisfiable (non-vacuity): 4 sets, set 3 holds the
shared lines, set 0 is tenant `true`'s, sets 1 and 2 tenant `false`'s, each PTE in its
owner's color. -/
theorem fix_inhabited :
    let own := fun a => decide (a % 4 = 0)
    let sh := fun a => decide (a % 4 = 3)
    let so := fun j => if j % 4 = 3 then none else some (decide (j % 4 = 0))
    (∀ a, sh a = false → so (a % 4) = some (own a)) ∧
    (∀ a, sh a = false → so (id a % 4) = some (own a)) ∧
    (∀ c, sh c = true → so (c % 4) = none) := by
  refine ⟨fun a h => ?_, fun a h => ?_, fun c h => ?_⟩ <;> simp_all [Nat.mod_mod]

end FormLang.Tenancy.Shared
