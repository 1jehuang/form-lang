import FormLang.RustIsolation

/-!
# Snapshot freeze / thaw / fork preserve tenant isolation, and the clock resyncs with no drift

Extends the composed machine of `RustIsolation` (tenant syscalls + CAS
publication, `noninterference`) with the snapshot operations of the Rust
kernel and per-tenant `CLOCK_MONOTONIC`:

| op | Rust | model |
|---|---|---|
| `freeze u id now` | `snapshot::freeze`, `live_snapshot::freeze` | records `u`'s files (relative to its root), CSPRNG state, `mono_lag` and the host freeze time, in `u`'s own snapshot namespace |
| `thaw by o id w now e` | `snapshot::thaw` (gate `may_thaw`, `restore_owner_only`), `live_snapshot::thaw` | gate; replaces the files under `w`'s root with the snapshot, **re-seeds** the CSPRNG (`base_rng.thaw()` = `reseed_mix` with fresh entropy `e`), sets `mono_lag := thaw_mono_lag(lag, frozen, now)` |
| `clock u now` | `clock_resync::guest_mono` (vDSO + `clock_gettime`) | returns `now - lag u` (wrapping u64) |

`by = some t` is a tenant request (side door); `by = none` is the host
control plane (operator fork into any tenant).

Main results (0 sorry, standard axioms only):

* **Clock** (`BitVec 64`, i.e. exactly the Rust wrapping arithmetic):
  `thaw_resumes_exact` (the clone reads at thaw exactly what the source read
  at freeze: never backward, never forward), `thaw_no_drift` (afterwards it
  advances by exactly the elapsed host time), `thaw_no_drift_nat` (the same
  without wraparound in ℕ while it fits), `chain_resumes` (for freeze/thaw
  chains of any length), and `thaw_clock_e2e` (on the machine: tenant `w`'s
  `clock` op right after a thaw returns the source's frozen reading, and
  `dt` later that plus `dt`).
* **Isolation**: `xgood_step` (the composed invariant `Good` survives every
  snapshot op), `xrespect` (a freeze/thaw/clock op attributed to `a` leaves
  every other tenant's extended view (memory, files, pids, quota, CSPRNG,
  clock lag, own snapshots) unchanged), `tenant_thaw_gate` (a tenant can
  neither restore another tenant's snapshot nor thaw into another tenant),
  `xconsistent`, and the top-level `xnoninterference`: for every trace of
  syscalls, CAS publications, freezes, thaws, forks and clock reads in which
  control-plane forks do not cross tenants (`NoCrossFork`), tenant `u`'s
  outputs and final extended view equal those of the run with every other
  tenant's operations removed.
* **Fork re-seed**: `fork_reseeds_distinct` (two clones forked from one
  snapshot with different entropy have different CSPRNG states, from
  `lemma_mix_injective`), and `fork_rng_private` (the clone's CSPRNG is a
  function of the snapshot and its own entropy only).

Explicit hypotheses: those of `RustIsolation.noninterference` (A1, C2, C3),
plus `NoCrossFork` for `xnoninterference`: a control-plane fork of tenant
`o`'s snapshot into tenant `w ≠ o` is an operator *declassification* of `o`'s
files into `w` (it is still integrity-safe: `xrespect` holds for it, it
changes only `w`'s view). `MixInj` (the Verus `lemma_mix_injective` at
`k = 0`) for `fork_reseeds_distinct`.

Not covered: memory images (`live_snapshot` re-maps the address space; the
model restores files, CSPRNG and clock), the CLOCK_REALTIME resync
(`resync_realtime`, a host-supplied value), and snapshot quota.
-/

namespace FormLang.RustSnapshot
open FormLang FormLang.RustIsolation

/-! ## Clock: `clock_resync.rs` over `BitVec 64` (wrapping u64) -/

/-- `clock_resync::guest_mono`: `host_ns.wrapping_sub(mono_lag)`. -/
def guestMono (host lag : BitVec 64) : BitVec 64 := host - lag

/-- `clock_resync::thaw_mono_lag`: `src_lag.wrapping_add(now_ns.wrapping_sub(frozen_ns))`. -/
def thawLag (lag frozen now : BitVec 64) : BitVec 64 := lag + (now - frozen)

/-- Thaw resumes at exactly the frozen reading (never backward, never forward),
including a thaw whose host clock is behind the freeze clock (cross-boot). -/
theorem thaw_resumes_exact (lag frozen now : BitVec 64) :
    guestMono now (thawLag lag frozen now) = guestMono frozen lag := by
  simp only [guestMono, thawLag, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  rw [show now + (-lag + (-now + frozen)) = (now + -now) + (frozen + -lag) by ac_rfl]
  simp [BitVec.add_neg_eq_sub]

/-- After the thaw the clone advances by exactly the elapsed host time (no drift). -/
theorem thaw_no_drift (lag frozen now dt : BitVec 64) :
    guestMono (now + dt) (thawLag lag frozen now) = guestMono frozen lag + dt := by
  simp only [guestMono, thawLag, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  rw [show now + dt + (-lag + (-now + frozen)) = (now + -now) + (frozen + -lag + dt) by ac_rfl]
  simp [BitVec.add_neg_eq_sub]

/-- The same in ℕ: while the reading fits in u64 it is the frozen reading plus `dt`. -/
theorem thaw_no_drift_nat (lag frozen now dt : BitVec 64)
    (h : (guestMono frozen lag).toNat + dt.toNat < 2 ^ 64) :
    (guestMono (now + dt) (thawLag lag frozen now)).toNat = (guestMono frozen lag).toNat + dt.toNat := by
  rw [thaw_no_drift, BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- `clock_resync::chain`: lag after a sequence of `(frozen, now)` freeze/thaw steps. -/
def chain (lag : BitVec 64) : List (BitVec 64 × BitVec 64) → BitVec 64
  | [] => lag
  | (f, n) :: tr => chain (thawLag lag f n) tr

/-- Chains of any length: the clock reads at each thaw exactly what it read at the
preceding freeze, so after any chain it equals the original reading plus the
total time spent *running* (thaw → next freeze), never counting frozen time. -/
theorem chain_resumes (lag f n : BitVec 64) (tr : List (BitVec 64 × BitVec 64)) :
    guestMono n (chain lag (tr ++ [(f, n)])) = guestMono f (chain lag tr) := by
  induction tr generalizing lag with
  | nil => exact thaw_resumes_exact lag f n
  | cons p tr ih => obtain ⟨f', n'⟩ := p; exact ih _

/-- Running time: the sum over the chain of `freeze_i+1 - thaw_i` (wrapping). -/
def runTime : BitVec 64 → List (BitVec 64 × BitVec 64) → BitVec 64 → BitVec 64
  | t0, [], read => read - t0
  | t0, (f, n) :: tr, read => (f - t0) + runTime n tr read

theorem split_sub (a b c : BitVec 64) : a - c = (b - c) + (a - b) := by
  simp only [BitVec.sub_eq_add_neg]
  rw [show b + -c + (a + -b) = (b + -b) + (a + -c) by ac_rfl]
  simp [BitVec.add_neg_eq_sub]

theorem chain_reading (lag t0 read : BitVec 64) (tr : List (BitVec 64 × BitVec 64)) :
    guestMono read (chain lag tr) = guestMono t0 lag + runTime t0 tr read := by
  induction tr generalizing lag t0 with
  | nil => simp only [chain, runTime, guestMono]; exact split_sub _ _ _
  | cons p tr ih =>
    obtain ⟨f, n⟩ := p
    simp only [chain, runTime]; rw [ih, thaw_resumes_exact]; simp only [guestMono]
    rw [split_sub f t0 lag, BitVec.add_assoc]

/-! ## Snapshot machine -/

/-- A frozen tenant image. -/
structure Snap where
  /-- files relative to the owner's root -/
  rel : List Nat → Option Nat
  rng : Nat
  lag : BitVec 64
  frozen : BitVec 64

structure XSys where
  sys : Sys
  /-- per-owner snapshot namespace: `snaps owner id` -/
  snaps : Nat → Nat → Option Snap
  lag : Nat → BitVec 64

def EPERM := 1

inductive XOp
  | k (o : Op)
  | freeze (u id : Nat) (now : BitVec 64)
  /-- `by = some t`: tenant `t` asks; `none`: control plane. Thaw snapshot
  `(o, id)` into tenant `w` at host time `now` with fresh entropy `e`. -/
  | thaw (by_ : Option Nat) (o id w : Nat) (now : BitVec 64) (e : Nat)
  | clock (u : Nat) (now : BitVec 64)

section
variable (c : IsoCfg)

/-- `snapshot::may_thaw` (`restore_owner_only`). -/
def mayThaw : Option Nat → Nat → Nat → Bool
  | none, _, _ => true
  | some t, o, w => t == o && w == o

def capture (u : Nat) (s : XSys) (now : BitVec 64) : Snap :=
  ⟨fun q => (view c u s.sys).fs (c.root u ++ q), s.sys.rng u, s.lag u, now⟩

def install (w : Nat) (sn : Snap) (now : BitVec 64) (e : Nat) (s : XSys) : XSys :=
  { s with
    sys := { s.sys with
      fs := fun p => if underP p (c.root w) then sn.rel (p.drop (c.root w).length) else s.sys.fs p
      rng := upd s.sys.rng w (c.mixR sn.rng e) }
    lag := upd s.lag w (thawLag sn.lag sn.frozen now) }

def xstep : XOp → XSys → XSys × Out
  | .k o, s => let r := step c o s.sys; ({ s with sys := r.1 }, r.2)
  | .freeze u id now, s =>
    match s.snaps u id with
    | some _ => (s, .error EEXIST)
    | none => ({ s with snaps := upd s.snaps u (upd (s.snaps u) id (some (capture c u s now))) }, .ok 0)
  | .thaw b o id w now e, s =>
    if mayThaw b o w then
      match s.snaps o id with
      | none => (s, .error ENOENT)
      | some sn => (install c w sn now e s, .ok 0)
    else (s, .error EPERM)
  | .clock u now, s => (s, .ok (guestMono now (s.lag u)).toNat)

def XGood (s : XSys) : Prop := Good c s.sys

/-- What tenant `u` observes: its `RustIsolation` view, its clock lag, its snapshots. -/
def xview (u : Nat) (s : XSys) : View × BitVec 64 × (Nat → Option Snap) :=
  (view c u s.sys, s.lag u, s.snaps u)

/-- Which tenant an op acts for (`none` = control plane). -/
def actor : XOp → Option Nat
  | .k (.t u _) => some u
  | .k (.publish _ _) => none
  | .freeze u _ _ => some u
  | .thaw b _ _ _ _ _ => b
  | .clock u _ => some u

/-- The tenant whose view a successful op may change. -/
def target : XOp → Option Nat
  | .k (.t u _) => some u
  | .k (.publish _ _) => none
  | .freeze u _ _ => some u
  | .thaw _ _ _ w _ _ => some w
  | .clock u _ => some u

theorem install_good {s : XSys} (g : XGood c s) (w sn now e) : XGood c (install c w sn now e s) := g

theorem xgood_step {s : XSys} (g : XGood c s) : ∀ o, XGood c (xstep c o s).1
  | .k o => good_step c g o
  | .freeze u id now => by
    simp only [xstep]; split
    · exact g
    · exact g
  | .thaw b o id w now e => by
    simp only [xstep]; split
    · split
      · exact g
      · exact g
    · exact g
  | .clock _ _ => g

/-- Installing a snapshot into `w` changes no other tenant's extended view. -/
theorem install_respect (hroots : RootsDisjoint c) {s : XSys} {v w} (hvw : v ≠ w) (sn now e) :
    xview c v (install c w sn now e s) = xview c v s := by
  have hU : ∀ {α} (f : Nat → α) x, upd f w x v = f v := by intros; simp [upd, hvw]
  simp only [xview, install]
  refine Prod.ext ?_ (by simp [upd, hvw])
  exact view_eq_of c (fun _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩) rfl (fun _ _ _ => rfl)
    (fun p hp => by
      have : underP p (c.root w) = false := by
        cases h : underP p (c.root w)
        · rfl
        · exact (hroots v w p hvw hp h).elim
      simp [this]) (fun _ _ => ⟨rfl, rfl⟩) rfl (hU _ _)

/-- **Integrity**: a snapshot-machine op changes the extended view of no tenant other
than its target (a tenant syscall: the caller; a freeze or clock read: the
caller; a thaw/fork: the tenant thawed into). -/
theorem xrespect (hroots : RootsDisjoint c) {s : XSys} (g : XGood c s) {v : Nat} :
    ∀ o, target o ≠ some v → (∀ h x, o ≠ .k (.publish h x)) → xview c v (xstep c o s).1 = xview c v s
  | .k (.t u o), ht, _ => by
    have huv : u ≠ v := fun h => ht (by subst h; rfl)
    simp only [xview, xstep, step]; rw [respect c hroots g huv o]
  | .k (.publish h x), _, hp => (hp h x rfl).elim
  | .freeze u id now, ht, _ => by
    have huv : u ≠ v := fun h => ht (by subst h; rfl)
    simp only [xstep]; split
    · rfl
    · simp only [xview, upd, Ne.symm huv, ite_false]
  | .thaw b o id w now e, ht, _ => by
    have hvw : v ≠ w := fun h => ht (by subst h; rfl)
    simp only [xstep]; split
    · split
      · rfl
      · exact install_respect c hroots hvw _ _ _
    · rfl
  | .clock _ _, _, _ => rfl

/-- `restore_owner_only` on the machine: a tenant's thaw of another tenant's
snapshot, or into another tenant, fails with `EPERM` and changes nothing. -/
theorem tenant_thaw_gate {s : XSys} {t o id w now e} (h : t ≠ o ∨ w ≠ o) :
    xstep c (.thaw (some t) o id w now e) s = (s, .error EPERM) := by
  have : mayThaw (some t) o w = false := by
    rcases h with h | h <;> simp [mayThaw, h]
  simp [xstep, this]

/-- The view of `w` after installing a snapshot depends only on the snapshot,
`now`, `e`, and `w`'s view before. -/
theorem install_view (s : XSys) (w sn now e) :
    xview c w (install c w sn now e s) =
      ({ (view c w s.sys) with
          fs := fun p => if underP p (c.root w) then sn.rel (p.drop (c.root w).length) else none
          rng := c.mixR sn.rng e },
        thawLag sn.lag sn.frozen now, s.snaps w) := by
  simp only [xview, install, view, upd, ite_true]
  refine Prod.ext ?_ rfl
  simp only [View.mk.injEq, true_and, and_true]
  funext p
  by_cases h : underP p (c.root w) <;> simp [h]

theorem capture_eq {s1 s2 : XSys} {u} (hv : xview c u s1 = xview c u s2) (now) :
    capture c u s1 now = capture c u s2 now := by
  simp only [xview, Prod.mk.injEq] at hv
  obtain ⟨hv, hl, _⟩ := hv
  have hr := congrArg View.rng hv
  simp only [view] at hr
  simp only [capture, hv, hl, hr]

/-- Control-plane forks never cross tenants (else: operator declassification). -/
def CrossFree : XOp → Prop
  | .thaw none o _ w _ _ => o = w
  | _ => True

/-- **Confidentiality**: an op acting for `u`, a control-plane op targeting `u`
(that is not a cross-tenant fork), or a CAS publication, has a result and a
next `u`-view determined by `u`'s current extended view. -/
theorem xconsistent {s1 s2 : XSys} (g1 : XGood c s1) (g2 : XGood c s2) {u : Nat}
    (hv : xview c u s1 = xview c u s2) :
    ∀ o, (actor o = some u ∨ (actor o = none ∧ (target o = some u ∨ target o = none))) →
      CrossFree o →
      xview c u (xstep c o s1).1 = xview c u (xstep c o s2).1 ∧ (xstep c o s1).2 = (xstep c o s2).2
  | .k o, ha, _ => by
    simp only [xview, Prod.mk.injEq] at hv
    obtain ⟨hv, hl, hs⟩ := hv
    obtain ⟨h1, h2⟩ := consistent c g1 g2 hv o (by
      intro v o' e; subst e
      rcases ha with ha | ⟨ha, _⟩ <;> simp [actor] at ha; exact ha)
    exact ⟨by simp only [xview, xstep, h1, hl, hs], h2⟩
  | .freeze v id now, ha, _ => by
    have : v = u := by rcases ha with ha | ⟨ha, _⟩ <;> simp [actor] at ha; exact ha
    subst this
    have hs := congrArg (fun x => x.2.2) hv; simp only [xview] at hs
    have hc := capture_eq c hv now
    simp only [xstep, hs]; split
    · exact ⟨hv, rfl⟩
    · refine ⟨?_, rfl⟩
      simp only [xview, Prod.mk.injEq] at hv ⊢
      obtain ⟨a, b, d⟩ := hv
      exact ⟨a, b, by simp [upd, hs, hc]⟩
  | .thaw b o id w now e, ha, hcf => by
    have hs := congrArg (fun x => x.2.2) hv; simp only [xview] at hs
    -- whenever the gate passes, `o = w = u`
    by_cases hg : mayThaw b o w = true
    · have how : o = u ∧ w = u := by
        rcases ha with ha | ⟨ha, ht⟩
        · simp only [actor] at ha; subst ha; simp [mayThaw] at hg; exact ⟨hg.1.symm, hg.2.trans hg.1.symm⟩
        · simp only [actor] at ha; subst ha
          simp only [CrossFree] at hcf; subst hcf
          rcases ht with ht | ht <;> simp [target] at ht; exact ⟨ht, ht⟩
      obtain ⟨rfl, rfl⟩ := how
      simp only [xstep, hg, ite_true, hs]
      split
      · exact ⟨hv, rfl⟩
      · refine ⟨?_, rfl⟩
        rw [install_view, install_view]
        simp only [xview, Prod.mk.injEq] at hv
        rw [hv.1, hs]
    · simp only [xstep, hg]; exact ⟨hv, rfl⟩
  | .clock v now, ha, _ => by
    have : v = u := by rcases ha with ha | ⟨ha, _⟩ <;> simp [actor] at ha; exact ha
    subst this
    have hl := congrArg (fun x => x.2.1) hv; simp only [xview] at hl
    simp only [xstep, hl]; exact ⟨hv, by simp⟩

def xrun : List XOp → XSys → XSys
  | [], s => s
  | o :: tr, s => xrun tr (xstep c o s).1

def isPub : XOp → Bool
  | .k (.publish _ _) => true
  | _ => false

/-- Outputs delivered to tenant `u`: results of the ops it issued, and of CAS publications. -/
def xouts (u : Nat) : List XOp → XSys → List Out
  | [], _ => []
  | o :: tr, s =>
    if actor o = some u ∨ isPub o = true then (xstep c o s).2 :: xouts u tr (xstep c o s).1
    else xouts u tr (xstep c o s).1

/-- Keep `u`'s own ops, control-plane ops targeting `u`, and CAS publications. -/
def keepFor (u : Nat) (o : XOp) : Prop :=
  actor o = some u ∨ (actor o = none ∧ (target o = some u ∨ target o = none))

instance (u : Nat) (o : XOp) : Decidable (keepFor u o) := by unfold keepFor; infer_instance

def xpurge (u : Nat) : List XOp → List XOp
  | [] => []
  | o :: tr => if keepFor u o then o :: xpurge u tr else xpurge u tr

def NoCrossFork (tr : List XOp) : Prop := ∀ o ∈ tr, CrossFree o

theorem xgood_run {s : XSys} (g : XGood c s) : ∀ tr, XGood c (xrun c tr s)
  | [] => g
  | o :: tr => xgood_run (xgood_step c g o) tr

theorem drop_view (hroots : RootsDisjoint c) {s : XSys} (g : XGood c s) {u : Nat} :
    ∀ o, ¬ keepFor u o → xview c u (xstep c o s).1 = xview c u s
  | .k (.t v o'), h => xrespect c hroots g _ (by
      intro ht; apply h; left; simpa [actor, target] using ht) (by intro _ _ e; cases e)
  | .k (.publish _ _), h => (h (Or.inr ⟨rfl, Or.inr rfl⟩)).elim
  | .freeze v id now, h => xrespect c hroots g _ (by
      intro ht; apply h; left; simpa [actor, target] using ht) (by intro _ _ e; cases e)
  | .thaw none o id w now e, h => xrespect c hroots g _ (by
      intro ht; exact h (Or.inr ⟨rfl, Or.inl ht⟩)) (by intro _ _ e; cases e)
  | .thaw (some t) o id w now e, h => by
    have htu : t ≠ u := fun e => h (Or.inl (by simp [actor, e]))
    simp only [xstep]; split
    · next hg =>
      simp [mayThaw] at hg
      split
      · rfl
      · exact install_respect c hroots (fun e => htu (hg.1 ▸ hg.2 ▸ e.symm)) _ _ _
    · rfl
  | .clock _ _, _ => rfl

theorem isPub_iff {o : XOp} : isPub o = true ↔ ∃ h x, o = .k (.publish h x) := by
  cases o with
  | k o => cases o <;> simp [isPub]
  | _ => simp [isPub]

theorem kept_out {u : Nat} {o : XOp} (h : ¬ keepFor u o) :
    ¬ (actor o = some u ∨ isPub o = true) := by
  rw [isPub_iff]
  rintro (ha | ⟨h', x, rfl⟩)
  · exact h (Or.inl ha)
  · exact h (Or.inr ⟨rfl, Or.inr rfl⟩)

theorem kept_in {u : Nat} {o : XOp} (h : keepFor u o) :
    (actor o = some u ∨ isPub o = true) ∨ actor o = none ∧ target o = some u := by
  rw [isPub_iff]
  rcases h with h | ⟨ha, ht | ht⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨ha, ht⟩
  · left; right
    cases o with
    | k o => cases o with
      | t => simp [actor] at ha
      | publish h x => exact ⟨h, x, rfl⟩
    | freeze => simp [actor] at ha
    | thaw => simp [target] at ht
    | clock => simp [actor] at ha

theorem xni_gen (hroots : RootsDisjoint c) (u : Nat) : ∀ (tr : List XOp) {s1 s2 : XSys},
    NoCrossFork tr → XGood c s1 → XGood c s2 → xview c u s1 = xview c u s2 →
    xview c u (xrun c tr s1) = xview c u (xrun c (xpurge u tr) s2) ∧
      xouts c u tr s1 = xouts c u (xpurge u tr) s2
  | [], _, _, _, _, _, hv => ⟨hv, rfl⟩
  | o :: tr, s1, s2, hcf, g1, g2, hv => by
    have hcf' : NoCrossFork tr := fun o' h => hcf o' (List.mem_cons_of_mem _ h)
    by_cases hk : keepFor u o
    · obtain ⟨h1, h2⟩ := xconsistent c g1 g2 hv o hk (hcf o (List.mem_cons_self ..))
      have ih := xni_gen hroots u tr hcf' (xgood_step c g1 o) (xgood_step c g2 o) h1
      simp only [xrun, xouts, xpurge, hk, ite_true]
      refine ⟨ih.1, ?_⟩
      rcases kept_in hk with hd | ⟨ha, _⟩
      · simp only [hd, ite_true, h2, ih.2]
      · have : ¬ (actor o = some u ∨ isPub o = true) := by
          rw [isPub_iff]; rintro (h | ⟨h, x, rfl⟩)
          · rw [ha] at h; cases h
          · simp [target] at *
        simp only [this, ite_false, ih.2]
    · have hr := drop_view c hroots g1 o hk
      have ih := xni_gen hroots u tr hcf' (xgood_step c g1 o) g2 (hr.trans hv)
      simp only [xrun, xouts, xpurge, hk, ite_false, kept_out hk]
      exact ih

def xinit : XSys := ⟨init0, fun _ _ => none, fun _ => 0⟩

/-- **Snapshot-extended tenant noninterference.** For every interleaving of
tenant syscalls, CAS publications, freezes, tenant restores, control-plane
restores/forks (not crossing tenants) and clock reads, tenant `u`'s outputs
and final extended view (memory, files, pids, quota, CSPRNG, monotonic clock,
its snapshots) are those of the run with every other tenant's operations
removed. -/
theorem xnoninterference (hroots : RootsDisjoint c) (u : Nat) (tr : List XOp)
    (hcf : NoCrossFork tr) :
    xview c u (xrun c tr xinit) = xview c u (xrun c (xpurge u tr) xinit) ∧
      xouts c u tr xinit = xouts c u (xpurge u tr) xinit :=
  xni_gen c hroots u tr hcf (good_init c) (good_init c) rfl

/-- Every op (including cross-tenant forks) preserves the composed invariant from boot. -/
theorem xreachable_good (tr : List XOp) : XGood c (xrun c tr xinit) := xgood_run c (s := xinit) (good_init c) tr

/-- Cross-tenant forks too change only the target's view (integrity always holds). -/
theorem fork_only_target (hroots : RootsDisjoint c) {s : XSys} (g : XGood c s) {o id w v now e}
    (hvw : v ≠ w) : xview c v (xstep c (.thaw none o id w now e) s).1 = xview c v s :=
  xrespect c hroots g _ (by simp [target, Ne.symm hvw]) (by intro _ _ e; cases e)

/-! ## Fork re-seed and clock on the machine -/

/-- `rng_core::lemma_mix_injective` at `k = 0`: distinct entropy, distinct state. -/
def MixInj : Prop := ∀ s e f, e ≠ f → c.mixR s e ≠ c.mixR s f

/-- Two clones forked from one snapshot with different entropy never share a CSPRNG state. -/
theorem fork_reseeds_distinct (hm : MixInj c) {s1 s2 : XSys} {o id w1 w2 now1 now2 e1 e2 sn}
    (h1 : s1.snaps o id = some sn) (h2 : s2.snaps o id = some sn) (he : e1 ≠ e2) :
    (xstep c (.thaw none o id w1 now1 e1) s1).1.sys.rng w1 ≠
      (xstep c (.thaw none o id w2 now2 e2) s2).1.sys.rng w2 := by
  simp [xstep, mayThaw, h1, h2, install, upd]; exact hm _ _ _ he

/-- The clone's CSPRNG is `mixR` of the frozen state and its own entropy only. -/
theorem fork_rng_private {s : XSys} {b o id w now e sn} (hg : mayThaw b o w = true)
    (h : s.snaps o id = some sn) :
    (xstep c (.thaw b o id w now e) s).1.sys.rng w = c.mixR sn.rng e := by
  simp [xstep, hg, h, install, upd]

/-- End to end on the machine: freeze tenant `u` at host time `f`, thaw (restore or
fork) into `w` at host time `n`; `w`'s `clock` at `n + dt` returns exactly
`u`'s reading at `f`, plus `dt`. -/
theorem thaw_clock_e2e {s : XSys} {u id w b f n dt e} (hfree : s.snaps u id = none)
    (hg : mayThaw b u w = true) :
    let s1 := (xstep c (.freeze u id f) s).1
    let s2 := (xstep c (.thaw b u id w n e) s1).1
    (xstep c (.clock w (n + dt)) s2).2 = .ok (guestMono f (s.lag u) + dt).toNat ∧
      (xstep c (.clock u f) s).2 = .ok (guestMono f (s.lag u)).toNat := by
  simp [xstep, hfree, hg, upd, capture, install, thaw_no_drift]

end
end FormLang.RustSnapshot
