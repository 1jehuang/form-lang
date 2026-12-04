import FormLang.TenancySetTlb

/-!
# TLB eviction without a TLB flush

Question (16): can the eviction switch `epre` of `TenancySetMin` drop its TLB flush
and rely on its eviction loads (which retag every TLB set) instead?

* `tlb_evict_leaks`: **not if the switch code runs under the incoming tenant's PCID**.
  The switch's own TLB misses then count the sets last tagged by someone else, which
  reveals whether another tenant ran.
* `kevict_ni`: **yes if the switch code runs under a dedicated kernel PCID `K`**. The
  eviction loads retag every set to `K`, so the next switch always misses exactly
  once (the set the tenant touched). Exact price per access (`kstep`): `n + 1`
  instructions, 2 cache misses, 2 TLB misses, no flush. This is `n + 1` TLB misses
  cheaper than `epre`, and saves the flush.
-/

namespace FormLang.Tenancy.SetHw

variable {Tn : Type} [DecidableEq Tn] (n : Nat)

/-- **Eviction without TLB flush, under the tenant's PCID, leaks** (2 sets, kernel
lines 0 and 1, tenant `true` owns address 2, `false` owns 4). -/
theorem tlb_evict_leaks : ¬ NI 2 (fun a => decide (a = 2)) (loads id 2) := by
  intro h
  have := h false [(false, .ld 4), (true, .ld 2), (false, .ld 4)] ⟨fun _ => 0, fun _ => none, fun _ => none⟩
  revert this; decide

variable (own : Nat → Tn) (K : Tn)

/-- Switch code runs under the kernel's PCID `K`. -/
def stepK (pre : List I) (u : Tn) (o : Op) (s : S Tn) : S Tn × Nat × C :=
  let r := exL n K pre s
  if own o.addr = u then
    let r2 := ex1 n u o.raw r.1
    (r2.1, r.1.mem o.addr, r.2 + r2.2)
  else (r.1, 0, r.2 + ⟨1, 0, 0, 0⟩)

def obsK (pre : List I) (u : Tn) : List (Tn × Op) → S Tn → List (Nat × C)
  | [], _ => []
  | (v, o) :: t, s =>
    let r := stepK n own K pre v o s
    (if v = u then [(r.2.1, r.2.2)] else []) ++ obsK pre u t r.1

theorem loads_runK (k : Nat → Nat) (hk : ∀ j, j < n → k j % n = j) (j0 : Nat)
    (s : S Tn) (hc : ∀ j, j < n → j ≠ j0 → s.cache j = some (k j)) (hc0 : s.cache j0 ≠ some (k j0))
    (ht : ∀ j, j < n → j ≠ j0 → s.tlb j = some (K, k j)) (ht0 : s.tlb j0 ≠ some (K, k j0)) :
    ∀ m, m ≤ n →
      (∀ j, (exL n K (loads k m) s).1.cache j = if j < m then some (k j) else s.cache j) ∧
      (∀ j, (exL n K (loads k m) s).1.tlb j = if j < m then some (K, k j) else s.tlb j) ∧
      (exL n K (loads k m) s).1.mem = s.mem ∧
      (exL n K (loads k m) s).2 = ⟨m, if j0 < m then 1 else 0, if j0 < m then 1 else 0, 0⟩
  | 0, _ => ⟨fun _ => by simp [loads, exL], fun _ => by simp [loads, exL], rfl, rfl⟩
  | m + 1, hm => by
    obtain ⟨h1, h2, h3, h4⟩ := loads_runK k hk j0 s hc hc0 ht ht0 m (Nat.le_of_succ_le hm)
    have hkm : k m % n = m := hk m (by omega)
    simp only [loads, exL_append, exL]
    refine ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩
    · simp only [ex1, upd, hkm, h1]
      by_cases e : j = m
      · subst e; simp
      · by_cases hj : j < m
        · simp [e, hj, show j < m + 1 by omega]
        · simp [e, hj, show ¬ j < m + 1 by omega]
    · simp only [ex1, upd, hkm, h2]
      by_cases e : j = m
      · subst e; simp
      · by_cases hj : j < m
        · simp [e, hj, show j < m + 1 by omega]
        · simp [e, hj, show ¬ j < m + 1 by omega]
    · simp [ex1, h3]
    · rw [h4]
      have hcm : (exL n K (loads k m) s).1.cache m = s.cache m := by rw [h1]; simp
      have htm : (exL n K (loads k m) s).1.tlb m = s.tlb m := by rw [h2]; simp
      simp only [ex1, acc, hkm, hcm, htm]
      refine C.ext' ?_ ?_ ?_ ?_
      · simp; rfl
      · simp only [add_cmiss]
        by_cases e : m = j0
        · subst e; simp [hc0, show ¬ m < m by omega]; rfl
        · rw [hc m (by omega) e]
          by_cases hj : j0 < m
          · simp [hj, show j0 < m + 1 by omega]; rfl
          · simp [hj, show ¬ j0 < m + 1 by omega]; rfl
      · simp only [add_tmiss]
        by_cases e : m = j0
        · subst e; simp [ht0, show ¬ m < m by omega]; rfl
        · rw [ht m (by omega) e]
          by_cases hj : j0 < m
          · simp [hj, show j0 < m + 1 by omega]; rfl
          · simp [hj, show ¬ j0 < m + 1 by omega]; rfl
      · simp; rfl

/-- Invariant: every set holds its kernel line (cache and `K`-tagged TLB) except one
set `j0`. -/
def KInv (k : Nat → Nat) (s : S Tn) : Prop :=
  ∃ j0, j0 < n ∧ (∀ j, j < n → j ≠ j0 → s.cache j = some (k j)) ∧ s.cache j0 ≠ some (k j0) ∧
    (∀ j, j < n → j ≠ j0 → s.tlb j = some (K, k j)) ∧ s.tlb j0 ≠ some (K, k j0)

/-- Well-formed: tenants are not `K`, access only their own addresses, never a kernel line. -/
def KWF (k : Nat → Nat) (t : List (Tn × Op)) : Prop :=
  ∀ p ∈ t, p.1 ≠ K ∧ own p.2.addr = p.1 ∧ k (p.2.addr % n) ≠ p.2.addr

theorem kstep (k : Nat → Nat) (hn : 0 < n) (hk : ∀ j, j < n → k j % n = j) (u : Tn) (o : Op)
    (s : S Tn) (hs : KInv n K k s) (huK : u ≠ K) (ho : own o.addr = u) (hko : k (o.addr % n) ≠ o.addr) :
    KInv n K k (stepK n own K (loads k n) u o s).1 ∧
    (stepK n own K (loads k n) u o s).2 = (s.mem o.addr, (⟨n + 1, 2, 2, 0⟩ : C)) ∧
    (∀ a, a ≠ o.addr → (stepK n own K (loads k n) u o s).1.mem a = s.mem a) ∧
    (stepK n own K (loads k n) u o s).1.mem o.addr = (ex1 n u o.raw ⟨s.mem, fun _ => none, fun _ => none⟩).1.mem o.addr := by
  obtain ⟨j0, hj0, hc, hc0, ht, ht0⟩ := hs
  obtain ⟨h1, h2, h3, h4⟩ := loads_runK n K k hk j0 s hc hc0 ht ht0 n (Nat.le_refl n)
  have hlt : o.addr % n < n := Nat.mod_lt _ hn
  have hC : (exL n K (loads k n) s).1.cache = fun j => if j < n then some (k j) else s.cache j := funext h1
  have hT : (exL n K (loads k n) s).1.tlb = fun j => if j < n then some (K, k j) else s.tlb j := funext h2
  have pre_run : exL n K (loads k n) s =
      (⟨s.mem, fun j => if j < n then some (k j) else s.cache j,
        fun j => if j < n then some (K, k j) else s.tlb j⟩, ⟨n, 1, 1, 0⟩) := by
    rw [← hC, ← hT, ← h3]; simp only [hj0, ↓reduceIte] at h4; rw [← h4]
  simp only [stepK, pre_run, ho, ↓reduceIte]
  have hne : ¬ some (k (o.addr % n)) = some o.addr := by simpa using hko
  have hneT : ¬ some (K, k (o.addr % n)) = some (u, o.addr) := by simp [Ne.symm huK]
  have hneT' : ¬ some (u, o.addr) = some (K, k (o.addr % n)) := by simp [huK]
  cases o with
  | ld a =>
    simp only [Op.raw, ex1, Op.addr] at *
    refine ⟨⟨a % n, hlt, fun j hj hj' => ?_, ?_, fun j hj hj' => ?_, ?_⟩, ?_, by intros; trivial, by simp⟩
    · simp [upd, hj', hj]
    · simpa [upd] using fun h => hko h.symm
    · simp [upd, hj', hj]
    · simp only [upd, ↓reduceIte]; exact hneT'
    · refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [acc, hlt, hne, hneT] <;> omega
  | st a v =>
    simp only [Op.raw, ex1, Op.addr] at *
    refine ⟨⟨a % n, hlt, fun j hj hj' => ?_, ?_, fun j hj hj' => ?_, ?_⟩, ?_, fun b hb => ?_, by simp [upd]⟩
    · simp [upd, hj', hj]
    · simpa [upd] using fun h => hko h.symm
    · simp [upd, hj', hj]
    · simp only [upd, ↓reduceIte]; exact hneT'
    · refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [acc, hlt, hne, hneT] <;> omega
    · simp [upd, hb]

/-- **Eviction under a kernel PCID, no flushes at all, is noninterfering** (timing
included) on well-formed traces from an invariant state. -/
theorem kevict_ni (k : Nat → Nat) (hn : 0 < n) (hk : ∀ j, j < n → k j % n = j) (u : Tn)
    (t : List (Tn × Op)) (hw : KWF n own K k t) (s : S Tn) (hs : KInv n K k s) :
    obsK n own K (loads k n) u t s = obsK n own K (loads k n) u (purge u t) s := by
  have key : ∀ (t : List (Tn × Op)) (s s' : S Tn), KWF n own K k t → KInv n K k s → KInv n K k s' →
      (∀ a, own a = u → s.mem a = s'.mem a) →
      obsK n own K (loads k n) u t s = obsK n own K (loads k n) u (purge u t) s' := by
    intro t
    induction t with
    | nil => intro _ _ _ _ _ _; rfl
    | cons p t ih =>
      intro s s' hw hs hs' hm
      obtain ⟨v, o⟩ := p
      obtain ⟨hvK, ho, hko⟩ := hw _ List.mem_cons_self
      simp only at hvK ho hko
      have hw' : KWF n own K k t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
      obtain ⟨e1, e2, e3, e4⟩ := kstep n own K k hn hk v o s hs hvK ho hko
      by_cases hv : v = u
      · subst hv
        obtain ⟨f1, f2, f3, f4⟩ := kstep n own K k hn hk v o s' hs' hvK ho hko
        simp only [obsK, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
        rw [e2, f2, hm _ ho]
        refine congrArg _ (ih _ _ hw' e1 f1 fun a ha => ?_)
        by_cases ea : a = o.addr
        · subst ea; rw [e4, f4]; have hma := hm _ ha; cases o <;> simp_all [Op.raw, ex1, upd, Op.addr]
        · rw [e3 a ea, f3 a ea]; exact hm a ha
      · simp only [obsK, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
        refine ih _ _ hw' e1 hs' fun a ha => ?_
        rw [e3 a (fun ea => hv (ho ▸ ea ▸ ha))]; exact hm a ha
  exact key t s s hw hs hs (fun _ _ => rfl)

end FormLang.Tenancy.SetHw
