import FormLang.TenancySet

/-!
# Mixed-strategy minimality in the set model (cache)

A switch may mix flushes with accesses to any addresses (eviction). For the cache:
`cache_reset_per_set`: in every noninterfering switch, for every set shared by two
tenants, the switch contains a cache flush or an access to an address in that set.
So the cheapest switch pays, per shared set, the cheaper of the (whole-cache) flush
and one eviction access to that set: `cache_price_lower`.
-/

namespace FormLang.Tenancy.SetHw

variable {Tn : Type} [DecidableEq Tn] (n : Nat)

def InSet (i : Nat) : I → Prop | .ld a => a % n = i | .st a _ => a % n = i | _ => False

/-- Last address in set `j` accessed by `is`. -/
def lastIn (j : Nat) : List I → Option Nat
  | [] => none
  | .ld a :: is => match lastIn j is with | some b => some b | none => if a % n = j then some a else none
  | .st a _ :: is => match lastIn j is with | some b => some b | none => if a % n = j then some a else none
  | _ :: is => lastIn j is

theorem cache_after (u : Tn) (j : Nat) : ∀ (is : List I) (s : S Tn), .fc ∉ is →
    (exL n u is s).1.cache j = match lastIn n j is with | some b => some b | none => s.cache j
  | [], _, _ => rfl
  | i :: is, s, hf => by
    have hf' : .fc ∉ is := fun h => hf (List.mem_cons_of_mem _ h)
    have ih := cache_after u j is (ex1 n u i s).1 hf'
    simp only [exL]
    rw [ih]
    cases i with
    | ld a =>
      simp only [lastIn]; cases lastIn n j is <;> simp [ex1, upd] <;> split <;> simp_all [eq_comm]
    | st a v =>
      simp only [lastIn]; cases lastIn n j is <;> simp [ex1, upd] <;> split <;> simp_all [eq_comm]
    | fc => exact absurd List.mem_cons_self hf
    | ft => simp [lastIn, ex1]
    | nop => simp [lastIn, ex1]

theorem lastIn_none (i : Nat) : ∀ (is : List I), (∀ z ∈ is, ¬ InSet n i z) → lastIn n i is = none
  | [], _ => rfl
  | z :: zs, h => by
    have ih := lastIn_none i zs (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hz := h z List.mem_cons_self
    cases z <;> simp_all [lastIn, InSet]

/-- Cache misses of a flush-free code that avoids set `i` depend only on the cache
outside set `i`. -/
theorem cmiss_outside (u u' : Tn) (i : Nat) : ∀ (is : List I) (s s' : S Tn), .fc ∉ is →
    (∀ x ∈ is, ¬ InSet n i x) → (∀ j, j ≠ i → s.cache j = s'.cache j) →
    (exL n u is s).2.cmiss = (exL n u' is s').2.cmiss
  | [], _, _, _, _, _ => rfl
  | x :: is, s, s', hf, hi, h => by
    have hf' : .fc ∉ is := fun e => hf (List.mem_cons_of_mem _ e)
    have hi' : ∀ y ∈ is, ¬ InSet n i y := fun y hy => hi y (List.mem_cons_of_mem _ hy)
    have hx := hi x List.mem_cons_self
    simp only [exL, add_cmiss]
    have h1 : (ex1 n u x s).2.cmiss = (ex1 n u' x s').2.cmiss := by
      cases x with
      | ld a => simp only [ex1, acc]; rw [h (a % n) hx]
      | st a v => simp only [ex1, acc]; rw [h (a % n) hx]
      | fc => exact absurd List.mem_cons_self hf
      | ft => rfl
      | nop => rfl
    have h2 : ∀ j, j ≠ i → (ex1 n u x s).1.cache j = (ex1 n u' x s').1.cache j := by
      intro j hj
      cases x with
      | ld a => simp only [ex1, upd]; split <;> simp_all
      | st a v => simp only [ex1, upd]; split <;> simp_all
      | fc => exact absurd List.mem_cons_self hf
      | ft => exact h j hj
      | nop => exact h j hj
    rw [h1, cmiss_outside u u' i is _ _ hf' hi' h2]

variable (own : Nat → Tn)

/-- **Per shared set, flush or evict.** -/
theorem cache_reset_per_set (pre : List I) (hni : NI n own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (hset : x % n = y % n) (s : S Tn) :
    .fc ∈ pre ∨ ∃ z ∈ pre, InSet n (y % n) z := by
  have hxy : x ≠ y := fun h => hAB (hx ▸ hy ▸ h ▸ rfl)
  refine Classical.byContradiction fun hn => ?_
  have hf : .fc ∉ pre := fun h => hn (Or.inl h)
  have hi : ∀ z ∈ pre, ¬ InSet n (y % n) z := fun z hz h => hn (Or.inr ⟨z, hz, h⟩)
  have e := congrArg C.cmiss (two_traces n own pre hni A B hAB x y hx hy s)
  rw [exL_append, exL_append] at e
  simp only [add_cmiss] at e
  -- states before B's second step
  generalize hq : (step n own pre B (.ld y) s).1 = q at e
  have hq' : step n own pre A (.ld x) q = _ := rfl
  have hA : (step n own pre A (.ld x) q).1 = (ex1 n A (.ld x) (exL n A pre q).1).1 := by
    simp [step, Op.addr, hx, Op.raw]
  rw [hA] at e
  -- outside set i, the two states agree
  have hq1 : ∀ j, (step n own pre B (.ld y) s).1.cache j =
      (ex1 n B (.ld y) (exL n B pre s).1).1.cache j := by
    intro j; simp [step, Op.addr, hy, Op.raw]
  have agree : ∀ j, j ≠ y % n → (ex1 n A (.ld x) (exL n A pre q).1).1.cache j = q.cache j := by
    intro j hj
    have hjx : j ≠ x % n := hset ▸ hj
    simp only [ex1, upd, hjx, ↓reduceIte]
    rw [cache_after n A j pre q hf]
    rw [← hq, hq1 j]
    simp only [ex1, upd, hj, ↓reduceIte]
    rw [cache_after n B j pre s hf]
    cases lastIn n j pre <;> rfl
  rw [cmiss_outside n B B (y % n) pre _ q hf hi agree] at e
  have c1 : (exL n B pre (ex1 n A (.ld x) (exL n A pre q).1).1).1.cache (y % n) = some x := by
    rw [cache_after n B _ pre _ hf]
    have : lastIn n (y % n) pre = none := lastIn_none n _ pre hi
    rw [this]; simp [ex1, upd, hset]
  have c2 : (exL n B pre q).1.cache (y % n) = some y := by
    rw [cache_after n B _ pre _ hf]
    have : lastIn n (y % n) pre = none := lastIn_none n _ pre hi
    rw [this, ← hq]; exact (after_ld n own pre B y s hy).1
  have k1 : ∀ st : S Tn, st.cache (y % n) = some x → (exL n B [.ld y] st).2.cmiss = 1 := by
    intro st h; simp [exL, ex1, acc, h, hxy]; rfl
  have k2 : ∀ st : S Tn, st.cache (y % n) = some y → (exL n B [.ld y] st).2.cmiss = 0 := by
    intro st h; simp [exL, ex1, acc, h]; rfl
  rw [k1 _ c1, k2 _ c2] at e
  omega

/-- **Cache price lower bound.** If two tenants share set `y % n`, every
noninterfering switch costs, in the cache dimension, at least one instruction that is
a flush (whole cache, `flush ≥ 1`) or an eviction access to that set. -/
theorem cache_price_lower (pre : List I) (hni : NI n own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (hset : x % n = y % n) (s : S Tn) :
    (.fc ∈ pre ∧ 1 ≤ (exL n B pre s).2.flush) ∨ (∃ z ∈ pre, InSet n (y % n) z) := by
  rcases cache_reset_per_set n own pre hni A B hAB x y hx hy hset s with h | h
  · left; refine ⟨h, ?_⟩
    clear hni
    induction pre generalizing s with
    | nil => simp at h
    | cons z zs ih =>
      simp only [exL, add_flush]
      rcases List.mem_cons.1 h with rfl | h'
      · simp [ex1]
      · have := ih (ex1 n B z s).1 h'; omega
  · exact Or.inr h

/-! ## The eviction alternative in the set model -/

/-- Load one kernel line per set: `k j` lies in set `j`. -/
def loads (k : Nat → Nat) : Nat → List I
  | 0 => []
  | m + 1 => loads k m ++ [.ld (k m)]

/-- The mixed switch: evict every cache set by a kernel-line load, flush the TLB. -/
def epre (k : Nat → Nat) : List I := loads k n ++ [.ft]

theorem loads_run (k : Nat → Nat) (hk : ∀ j, j < n → k j % n = j) (u : Tn) (j0 : Nat)
    (s : S Tn) (hc : ∀ j, j < n → j ≠ j0 → s.cache j = some (k j)) (hc0 : s.cache j0 ≠ some (k j0))
    (ht : ∀ j, j < n → ∀ u', s.tlb j ≠ some (u', k j)) :
    ∀ m, m ≤ n →
      (∀ j, (exL n u (loads k m) s).1.cache j = if j < m then some (k j) else s.cache j) ∧
      (∀ j, (exL n u (loads k m) s).1.tlb j = if j < m then some (u, k j) else s.tlb j) ∧
      (exL n u (loads k m) s).1.mem = s.mem ∧
      (exL n u (loads k m) s).2 = ⟨m, if j0 < m then 1 else 0, m, 0⟩
  | 0, _ => ⟨fun _ => by simp [loads, exL], fun _ => by simp [loads, exL], rfl, rfl⟩
  | m + 1, hm => by
    obtain ⟨h1, h2, h3, h4⟩ := loads_run k hk u j0 s hc hc0 ht m (Nat.le_of_succ_le hm)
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
      have hcm : (exL n u (loads k m) s).1.cache m = s.cache m := by rw [h1]; simp
      have htm : (exL n u (loads k m) s).1.tlb m = s.tlb m := by rw [h2]; simp
      simp only [ex1, acc, hkm, hcm, htm]
      have ht' := ht m (by omega) u
      refine C.ext' ?_ ?_ ?_ ?_
      · simp; rfl
      · simp only [add_cmiss]
        by_cases e : m = j0
        · subst e; simp [hc0, show ¬ m < m by omega]; rfl
        · rw [hc m (by omega) e]
          by_cases hj : j0 < m
          · simp [hj, show j0 < m + 1 by omega]; rfl
          · simp [hj, show ¬ j0 < m + 1 by omega]; rfl
      · simp [ht']; rfl
      · simp; rfl

variable {own}

/-- Invariant of the eviction kernel: every set holds its kernel line except one set
`j0`, and no TLB entry holds a kernel line. -/
def EInv (k : Nat → Nat) (s : S Tn) : Prop :=
  ∃ j0, j0 < n ∧ (∀ j, j < n → j ≠ j0 → s.cache j = some (k j)) ∧ s.cache j0 ≠ some (k j0) ∧
    (∀ j, j < n → ∀ u', s.tlb j ≠ some (u', k j))

/-- Well-formed traces: tenants access only their own addresses, never a kernel line. -/
def EWF (k : Nat → Nat) (t : List (Tn × Op)) : Prop :=
  ∀ p ∈ t, own p.2.addr = p.1 ∧ k (p.2.addr % n) ≠ p.2.addr

theorem estep (k : Nat → Nat) (hn : 0 < n) (hk : ∀ j, j < n → k j % n = j) (u : Tn) (o : Op)
    (s : S Tn) (hs : EInv n k s) (ho : own o.addr = u) (hko : k (o.addr % n) ≠ o.addr) :
    EInv n k (step n own (epre n k) u o s).1 ∧
    (step n own (epre n k) u o s).2 = (s.mem o.addr, (⟨n + 2, 2, n + 1, 1⟩ : C)) ∧
    (∀ a, a ≠ o.addr → (step n own (epre n k) u o s).1.mem a = s.mem a) ∧
    (step n own (epre n k) u o s).1.mem o.addr = (ex1 n u o.raw ⟨s.mem, fun _ => none, fun _ => none⟩).1.mem o.addr := by
  obtain ⟨j0, hj0, hc, hc0, ht⟩ := hs
  obtain ⟨h1, h2, h3, h4⟩ := loads_run n k hk u j0 s hc hc0 ht n (Nat.le_refl n)
  have hlt : o.addr % n < n := Nat.mod_lt _ hn
  have pre_run : exL n u (epre n k) s =
      (⟨s.mem, (exL n u (loads k n) s).1.cache, fun _ => none⟩, ⟨n + 1, 1, n, 1⟩) := by
    simp only [epre, exL_append, exL, ex1, h3, h4, hj0, ↓reduceIte]
    refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp <;> rfl
  have hC : (exL n u (loads k n) s).1.cache = fun j => if j < n then some (k j) else s.cache j :=
    funext h1
  simp only [step, pre_run, ho, ↓reduceIte, hC]
  have hne : ¬ some (k (o.addr % n)) = some o.addr := by simpa using hko
  have hne' : ∀ u' j, j = o.addr % n → ¬ some (u, o.addr) = some (u', k j) := by
    intro u' j hj h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact hko (by rw [← hj]; exact h.2.symm)
  cases o with
  | ld a =>
    simp only [Op.raw, ex1, Op.addr] at *
    refine ⟨⟨a % n, hlt, fun j hj hj' => ?_, ?_, fun j hj u' => ?_⟩, ?_, by intros; trivial, by simp⟩
    · simp [upd, hj', hj]
    · simpa [upd] using fun h => hko h.symm
    · simp only [upd]; split
      · rename_i e; exact hne' u' j e
      · simp
    · refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [acc, hlt, hne] <;> omega
  | st a v =>
    simp only [Op.raw, ex1, Op.addr] at *
    refine ⟨⟨a % n, hlt, fun j hj hj' => ?_, ?_, fun j hj u' => ?_⟩, ?_, fun b hb => ?_, by simp [upd]⟩
    · simp [upd, hj', hj]
    · simpa [upd] using fun h => hko h.symm
    · simp only [upd]; split
      · rename_i e; exact hne' u' j e
      · simp
    · refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [acc, hlt, hne] <;> omega
    · simp [upd, hb]

/-- **The mixed eviction switch is noninterfering** (timing included) on well-formed
traces from an invariant state, and each own access costs exactly
`n + 2` instructions, 2 cache misses, `n + 1` TLB misses and 1 flush. -/
theorem evict_set_ni (k : Nat → Nat) (hn : 0 < n) (hk : ∀ j, j < n → k j % n = j) (u : Tn)
    (t : List (Tn × Op)) (hw : EWF (own := own) n k t) (s : S Tn) (hs : EInv n k s) :
    obs n own (epre n k) u t s = obs n own (epre n k) u (purge u t) s := by
  have key : ∀ (t : List (Tn × Op)) (s s' : S Tn), EWF (own := own) n k t → EInv n k s → EInv n k s' →
      (∀ a, own a = u → s.mem a = s'.mem a) →
      obs n own (epre n k) u t s = obs n own (epre n k) u (purge u t) s' := by
    intro t
    induction t with
    | nil => intro _ _ _ _ _ _; rfl
    | cons p t ih =>
      intro s s' hw hs hs' hm
      obtain ⟨v, o⟩ := p
      obtain ⟨ho, hko⟩ := hw _ List.mem_cons_self
      simp only at ho hko
      have hw' : EWF (own := own) n k t := fun q hq => hw q (List.mem_cons_of_mem _ hq)
      obtain ⟨e1, e2, e3, e4⟩ := estep n k hn hk v o s hs ho hko
      by_cases hv : v = u
      · subst hv
        obtain ⟨f1, f2, f3, f4⟩ := estep n k hn hk v o s' hs' ho hko
        simp only [obs, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
        rw [e2, f2, hm _ ho]
        refine congrArg _ (ih _ _ hw' e1 f1 fun a ha => ?_)
        by_cases ea : a = o.addr
        · subst ea; rw [e4, f4]; have hma := hm _ ha; cases o <;> simp_all [Op.raw, ex1, upd, Op.addr]
        · rw [e3 a ea, f3 a ea]; exact hm a ha
      · simp only [obs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
        refine ih _ _ hw' e1 hs' fun a ha => ?_
        rw [e3 a (fun ea => hv (ho ▸ ea ▸ ha))]; exact hm a ha
  exact key t s s hw hs hs (fun _ _ => rfl)

end FormLang.Tenancy.SetHw
