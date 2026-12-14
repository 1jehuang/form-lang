import FormLang.Architecture.ServicePilotStackResidue
import FormLang.Architecture.ServicePilotSupContext

/-! Residue freedom for instruction fetch, unconditional load residue freedom,
and supervisor fills that keep the walk's A/D memory writes.

Extends `ServicePilotStackResidue` and `ServicePilotSupContext`.

* Fetch model. `X86.step` has no instruction-fetch transition, so this file
  states one, `xfetch`/`fetchStep`, built only from existing `X86` pieces in
  the same shape as `X86.xlate`: CPL3 direct-map fetches fault; a TLB entry
  (current PCID, else global) is used if `fetchAllowed` (U, XD/NXE, SMEP);
  otherwise the hardware walk `walkFrom` (A bits set) checks `fetchAllowed`
  and fills the TLB. The fetched word is the post-walk memory at the frame.
  Assumption: fetch uses the same TLB/PSC/walk as data accesses (SDM 4.10.2
  permits split I/D TLBs; a separate ITLB satisfying `BootCache.Safe` would be
  covered by the same argument but is not modeled).
* `fetch_reach`/`fetch_avoids`/`fetch_not_table`: every successful CPL3 fetch
  from `Ready b t s` lands in `Reach t` (shared code page or `t`'s private
  pages), hence never in `Residue` and never on either tenant's table page.
  `fetch_reads`: the fetched word is `s.mem p`.
* `walkFrom_cong`: replacing memory off both tenants' table pages does not
  change the walk's leaf; `xlate_cong`: same translation outcome.
  `table_not_residue` gives the table/residue disjointness, so
  `ld_residue_free'` drops the same-translation premise of
  `ServicePilotStackResidue.ld_residue_free`: for `Ready b t s` and any `n`
  agreeing with `s.mem` off `Residue`, `ld` on `{s with mem := n}` loads the
  same register value (also when the load faults). `fetch_residue_free` is the
  fetch analogue.
* `fillAD`/`ctxFillAD`/`primeAD`: `ServicePilotSupContext.prime` with the
  four supervisor write misses also committing the walk's A/D memory writes.
  `primeAD_ready` and `primeAD_context` re-establish `Ready` and
  `Context (sup _) i`; `primeAD_same` shows the memory differs from the
  original only in A/D bits (`SameMem`).

Out of scope: cache/timing state, instruction decode, fetches spanning
pages. -/
namespace FormLang.Architecture.ServicePilotFetchResidue
open X86 X86.Ni Sys.KBootPages BootCacheLive
open ServicePilotStackResidue (Residue Reach reach_not_residue reach_not_table xlate_avoids
  xlate_read_mem)
open ServicePilotDenied (TableByte tbase entry_table link walk_writes pre_base cert_check)

/-! ## Fetch model -/

/-- Fetch translation miss: walk, check `fetchAllowed`, fill. -/
def fmiss (s : MSt) (va : Nat) :
    Option Nat × (Nat → Nat → Option Nat) × Nat × (Nat → Nat) :=
  let r := walkFrom s va
  match r.1 with
  | none => (none, s.tlb, r.2.1, r.2.2)
  | some L =>
    if fetchAllowed s L.u L.nx then
      (some (L.frame + va % 4096),
        fun q v => if q = (if L.g then GTAG else pcid s) ∧ v = vpn va
          then some (enc L (dBit (r.2.2 L.addr))) else s.tlb q v,
        r.2.1, r.2.2)
    else (none, s.tlb, r.2.1, r.2.2)

/-- Fetch translation (same shape as `X86.xlate`, fetch permissions). -/
def xfetch (s : MSt) (va : Nat) :
    Option Nat × (Nat → Nat → Option Nat) × Nat × (Nat → Nat) :=
  if KBASE ≤ va then
    (if s.cpl = 3 then none else some (va - KBASE), s.tlb, 0, s.mem) else
  match look s.tlb (pcid s) (vpn va) with
  | some v => ((if fetchAllowed s (uBit v) (xdBit v) then some (fr v + va % 4096) else none),
      s.tlb, 0, s.mem)
  | none => fmiss s va

/-- One instruction fetch at `rip`: the fetched word (or a fault) and the new state. -/
def fetchStep (s : MSt) (rip : Nat) : Option Nat × MSt :=
  match xfetch s rip with
  | (some pa, t, _, m) => (some (m pa), { s with tlb := t, mem := m, psc := fillPsc s rip })
  | (none, t, _, m) => (none, { s with tlb := t, mem := m, psc := fillPsc s rip })

theorem fetch_user {s : MSt} (user : s.cpl = 3) {u nx : Bool}
    (ok : fetchAllowed s u nx = true) : u = true := by
  cases u <;> simp_all [fetchAllowed]

/-- Every successful CPL3 fetch translation from `Ready` lands in `Reach t`. -/
theorem fetch_reach {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    {va p : Nat} (ok : (xfetch s va).1 = some p) : Reach t p := by
  by_cases hk : KBASE ≤ va
  · simp [xfetch, hk, h.user] at ok
  cases hit : look s.tlb (pcid s) (vpn va) with
  | some e =>
    simp only [xfetch, hk, hit, ite_false] at ok
    split at ok
    · next al =>
      have p' := Option.some.inj ok
      subst p'
      have u : uBit e = true := fetch_user h.user al
      unfold look at hit
      cases ht : s.tlb (pcid s) (vpn va) with
      | none =>
        rw [ht] at hit
        have g := h.tlb.globals _ _ hit
        simp [u] at g
      | some x =>
        simp only [ht, Option.some.injEq] at hit
        subst x
        have f := h.tlb.localFrame _ _ ht u
        have off := Nat.mod_lt va (by decide : 0 < 4096)
        unfold Reach
        cases t <;> simp [privateByte, Sys.KBootPages.root] at f ⊢ <;> omega
    · cases ok
  | none =>
    simp only [xfetch, hk, hit, ite_false, fmiss] at ok
    cases hw : (walkFrom s va).1 with
    | none => simp [hw] at ok
    | some L =>
      simp only [hw] at ok
      split at ok
      · next al =>
        have u := fetch_user h.user al
        have img := BootCacheWalk.walkFrom_image h.live h.psc va L hw u
        have p' := Option.some.inj ok
        subst p'
        have off := Nat.mod_lt va (by decide : 0 < 4096)
        unfold Reach
        rcases img.target with ⟨_, fr, _⟩ | ⟨_, fr, _⟩ | ⟨_, fr, _⟩ <;> rw [fr] <;>
          cases t <;> simp [privateByte, Sys.KBootPages.root] <;> omega
      · cases ok

theorem fetch_avoids {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    {va p : Nat} (ok : (xfetch s va).1 = some p) : ¬ Residue p :=
  reach_not_residue (fetch_reach h ok)

theorem fetch_not_table {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    {va p : Nat} (ok : (xfetch s va).1 = some p) (t' : Tenant) : ¬ TableByte t' p :=
  reach_not_table (fetch_reach h ok)

/-- Fetch memory agrees with `s.mem` off the active table pages. -/
theorem xfetch_mem {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (va a : Nat) : (xfetch s va).2.2.2 a = s.mem a ∨ TableByte t a := by
  have ww := ServicePilotDenied.walkFrom_writes h.live h.psc va a
  by_cases hk : KBASE ≤ va
  · simp [xfetch, hk]
  unfold xfetch
  simp only [hk, ite_false]
  split
  · exact Or.inl rfl
  · unfold fmiss
    generalize walkFrom s va = r at ww ⊢
    rcases r with ⟨_ | L, c, m⟩
    · exact ww
    · dsimp only; split <;> exact ww

/-- A successful CPL3 fetch from `Ready` returns `s.mem p` for a reachable,
non-residue, non-table `p`. -/
theorem fetch_reads {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (rip : Nat) {p : Nat} (ok : (xfetch s rip).1 = some p) :
    (fetchStep s rip).1 = some (s.mem p) ∧ Reach t p ∧ ¬ Residue p ∧
      ∀ t', ¬ TableByte t' p := by
  have r := fetch_reach h ok
  have m := (xfetch_mem h rip p).resolve_right (reach_not_table r)
  refine ⟨?_, r, reach_not_residue r, fun t' => reach_not_table r⟩
  unfold fetchStep
  generalize xfetch s rip = x at ok m ⊢
  rcases x with ⟨_ | pa, tl, c, mm⟩
  · cases ok
  · cases ok; exact congrArg some m

/-! ## Translation congruence off table pages -/

theorem table_not_residue (t : Tenant) (a : Nat) (h : TableByte t a) : ¬ Residue a := by
  unfold TableByte Residue at *
  cases t <;> simp [Sys.KBootPages.root] at h ⊢ <;> omega

/-- Two memories agreeing on tenant `t`'s table pages walk to the same leaf. -/
theorem walk_cong {b : ByteArray} (cert : Sys.KBootPages.check b = true) (t : Tenant) (va : Nat) :
    ∀ l w u x m n, l ≤ 3 → Tables b m → (∀ a, TableByte t a → n a = m a) →
      (walkL va l (tbase t l) w u x n).1 = (walkL va l (tbase t l) w u x m).1
  | 0, w, u, x, m, n, hl, _, ag => by
    have he := ag _ (entry_table t va 0 hl)
    rw [walkL, walkL, he]
    by_cases pr : present (m (tbase t 0 + idx va 0)) = true <;> simp [pr]
  | l+1, w, u, x, m, n, hl, tables, ag => by
    have he := ag _ (entry_table t va (l+1) hl)
    rw [walkL, walkL, he]
    by_cases pr : present (m (tbase t (l+1) + idx va (l+1))) = true
    · simp only [pr, ite_true]
      split
      · rfl
      · next np =>
        dsimp only
        rw [link cert tables t l (idx va (l+1)) (by omega) (Nat.mod_lt _ (by decide)) pr np]
        refine walk_cong cert t va l _ _ _ _ _ (by omega)
          (tables_preserved tables (sameMem_upd _ _ _ (same_setA _))) ?_
        intro a ha
        unfold upd; split
        · rfl
        · exact ag a ha
    · simp [pr]

theorem tables_agree {b : ByteArray} {m n : Nat → Nat} (tables : Tables b m)
    (ag : ∀ t a, TableByte t a → n a = m a) : Tables b n := by
  intro t l hl i hi
  rw [ag t _ (by unfold TableByte; omega)]
  exact tables t l hl i hi

/-- The hardware walk from a sound PSC start does not depend on memory off the
table pages; the walked memory still agrees with the new memory off them. -/
theorem walkFrom_cong {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (n : Nat → Nat)
    (ag : ∀ t' a, TableByte t' a → n a = s.mem a) (va : Nat) :
    (walkFrom { s with mem := n } va).1 = (walkFrom s va).1 ∧
      ∀ a, (walkFrom { s with mem := n } va).2.2 a = n a ∨ TableByte t a := by
  have cert := cert_check live.certified
  have tn := tables_agree live.tables ag
  have r3 : X86.root s = tbase t 3 := by rw [live.activeRoot]; simp [tbase]
  have viaBase : ∀ k w u x, k ≤ 3 →
      (walkL va k (tbase t k) w u x n).1 = (walkL va k (tbase t k) w u x s.mem).1 ∧
        ∀ a, (walkL va k (tbase t k) w u x n).2.2 a = n a ∨ TableByte t a :=
    fun k w u x hk => ⟨walk_cong cert t va k w u x s.mem n hk live.tables (ag t),
      walk_writes cert t va k w u x n hk tn⟩
  have viaPsc : ∀ k p, k ≤ 2 → s.psc (pcid s) k (pkey va k) = some p →
      p.1 = tbase t k := by
    intro k p hk h
    have pr := psc va k p hk h
    rw [r3] at pr
    exact pre_base cert t va k 3 _ _ _ _ p (by decide) live.tables pr
  have st : start { s with mem := n } va = start s va := rfl
  simp only [walkFrom, st]
  cases h0 : s.psc (pcid s) 0 (pkey va 0) with
  | some p =>
    simp only [X86.start, h0]; rw [viaPsc 0 p (by decide) h0]; exact viaBase 0 _ _ _ (by decide)
  | none =>
    cases h1 : s.psc (pcid s) 1 (pkey va 1) with
    | some p =>
      simp only [X86.start, h0, h1]; rw [viaPsc 1 p (by decide) h1]
      exact viaBase 1 _ _ _ (by decide)
    | none =>
      cases h2 : s.psc (pcid s) 2 (pkey va 2) with
      | some p =>
        simp only [X86.start, h0, h1, h2]; rw [viaPsc 2 p (by decide) h2]
        exact viaBase 2 _ _ _ (by decide)
      | none =>
        simp only [X86.start, h0, h1, h2, r3]; exact viaBase 3 _ _ _ (by decide)

theorem xmiss_fst (s : MSt) (va : Nat) (wr : Bool) :
    (xmiss s va wr).1 = match (walkFrom s va).1 with
      | none => none
      | some L => if allowed s wr L.w L.u L.pk then some (L.frame + va % 4096) else none := by
  unfold xmiss
  generalize walkFrom s va = r
  rcases r with ⟨_ | L, c, m⟩
  · rfl
  · dsimp only; split <;> rfl

/-- Same data translation outcome. -/
theorem xlate_cong {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (n : Nat → Nat)
    (ag : ∀ t' a, TableByte t' a → n a = s.mem a) (va : Nat) (wr : Bool) :
    (xlate { s with mem := n } va wr).1 = (xlate s va wr).1 := by
  have we := (walkFrom_cong live psc n ag va).1
  unfold xlate
  by_cases hk : KBASE ≤ va
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_left_of_eq_true _ _ (eq_true hk)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false hk), show hitOk { s with mem := n } va wr = hitOk s va wr from rfl]
  by_cases hh : hitOk s va wr = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hh), ite_eq_left_of_eq_true _ _ (eq_true hh)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hh), ite_eq_right_of_eq_false _ _ (eq_false hh), xmiss_fst, xmiss_fst, we]; rfl

/-- A read translation's memory agrees with `n` off the active table pages. -/
theorem xlate_read_cong {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (n : Nat → Nat)
    (ag : ∀ t' a, TableByte t' a → n a = s.mem a) (va a : Nat) :
    (xlate { s with mem := n } va false).2.2.2 a = n a ∨ TableByte t a := by
  have ww := (walkFrom_cong live psc n ag va).2 a
  unfold xlate
  by_cases hk : KBASE ≤ va
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]; exact Or.inl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
  by_cases hh : hitOk { s with mem := n } va false = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hh)]; exact Or.inl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
  unfold xmiss
  generalize walkFrom { s with mem := n } va = r at ww ⊢
  rcases r with ⟨_ | L, c, m⟩
  · exact ww
  · dsimp only
    by_cases al : allowed { s with mem := n } false L.w L.u L.pk = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true al)]; exact ww
    · rw [ite_eq_right_of_eq_false _ _ (eq_false al)]; exact ww

theorem fmiss_fst (s : MSt) (va : Nat) :
    (fmiss s va).1 = match (walkFrom s va).1 with
      | none => none
      | some L => if fetchAllowed s L.u L.nx then some (L.frame + va % 4096) else none := by
  unfold fmiss
  generalize walkFrom s va = r
  rcases r with ⟨_ | L, c, m⟩
  · rfl
  · dsimp only; split <;> rfl

/-- Same fetch translation outcome. -/
theorem xfetch_cong {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (n : Nat → Nat)
    (ag : ∀ t' a, TableByte t' a → n a = s.mem a) (va : Nat) :
    (xfetch { s with mem := n } va).1 = (xfetch s va).1 := by
  have we := (walkFrom_cong live psc n ag va).1
  unfold xfetch
  by_cases hk : KBASE ≤ va
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_left_of_eq_true _ _ (eq_true hk)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false hk)]
  show (match look s.tlb (pcid s) (vpn va) with
    | some v => ((if fetchAllowed s (uBit v) (xdBit v) then some (fr v + va % 4096) else none),
        s.tlb, 0, n)
    | none => fmiss { s with mem := n } va).1 = _
  cases look s.tlb (pcid s) (vpn va) with
  | some v => rfl
  | none => dsimp only; rw [fmiss_fst, fmiss_fst, we]; rfl

theorem xfetch_read_cong {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (n : Nat → Nat)
    (ag : ∀ t' a, TableByte t' a → n a = s.mem a) (va a : Nat) :
    (xfetch { s with mem := n } va).2.2.2 a = n a ∨ TableByte t a := by
  have ww := (walkFrom_cong live psc n ag va).2 a
  unfold xfetch
  by_cases hk : KBASE ≤ va
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]; exact Or.inl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
  split
  · exact Or.inl rfl
  · unfold fmiss
    generalize walkFrom { s with mem := n } va = r at ww ⊢
    rcases r with ⟨_ | L, c, m⟩
    · exact ww
    · dsimp only
      by_cases al : fetchAllowed { s with mem := n } L.u L.nx = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true al)]; exact ww
      · rw [ite_eq_right_of_eq_false _ _ (eq_false al)]; exact ww

theorem ag_of_off {n m : Nat → Nat} (off : ∀ a, ¬ Residue a → n a = m a) :
    ∀ t a, TableByte t a → n a = m a :=
  fun t a h => off a (table_not_residue t a h)

theorem ld_reg (s : MSt) (rd ra : Nat) :
    (step (.ld rd ra) s).1.reg rd = match (xlate s (s.reg ra) false).1 with
      | some pa => (xlate s (s.reg ra) false).2.2.2 pa
      | none => s.reg rd := by
  simp only [step]
  generalize xlate s (s.reg ra) false = x
  rcases x with ⟨_ | pa, tl, c, mm⟩ <;> simp [upd]

/-- `ld_residue_free` without the same-translation premise: from `Ready b t s`,
replacing any `Residue` words (all other state unchanged) never changes the
register `ld` writes, whether the load succeeds or faults. The translation
outcome is the same because the walk reads only table pages, which are
disjoint from `Residue`. -/
theorem ld_residue_free' {b : ByteArray} {t : Tenant} {s : MSt}
    (h : BootCacheWalk.Ready b t s) (n : Nat → Nat)
    (off : ∀ a, ¬ Residue a → n a = s.mem a) (rd ra : Nat) :
    (step (.ld rd ra) { s with mem := n }).1.reg rd = (step (.ld rd ra) s).1.reg rd := by
  have ag := ag_of_off off
  have e := xlate_cong h.live h.psc n ag (s.reg ra) false
  rw [ld_reg, ld_reg]
  show (match (xlate { s with mem := n } (s.reg ra) false).1 with
      | some pa => (xlate { s with mem := n } (s.reg ra) false).2.2.2 pa
      | none => s.reg rd) = _
  rw [e]
  cases ho : (xlate s (s.reg ra) false).1 with
  | none => rfl
  | some p =>
    dsimp only
    have r := ServicePilotStackResidue.xlate_reach h ho
    rw [(xlate_read_cong h.live h.psc n ag (s.reg ra) p).resolve_right (reach_not_table r),
      (xlate_read_mem h (s.reg ra) p).resolve_right (reach_not_table r)]
    exact off p (reach_not_residue r)

/-- The same-translation premise of `ld_residue_free`, derived. -/
theorem same_translation {b : ByteArray} {t : Tenant} {s : MSt}
    (h : BootCacheWalk.Ready b t s) (n : Nat → Nat)
    (off : ∀ a, ¬ Residue a → n a = s.mem a) (va : Nat) (wr : Bool) :
    (xlate { s with mem := n } va wr).1 = (xlate s va wr).1 :=
  xlate_cong h.live h.psc n (ag_of_off off) va wr

/-- Fetch analogue: replacing `Residue` words never changes the fetch outcome
(fault, or the fetched word). -/
theorem fetch_residue_free {b : ByteArray} {t : Tenant} {s : MSt}
    (h : BootCacheWalk.Ready b t s) (n : Nat → Nat)
    (off : ∀ a, ¬ Residue a → n a = s.mem a) (rip : Nat) :
    (fetchStep { s with mem := n } rip).1 = (fetchStep s rip).1 := by
  have ag := ag_of_off off
  have e := xfetch_cong h.live h.psc n ag rip
  have fs : ∀ x : MSt, (fetchStep x rip).1 = match (xfetch x rip).1 with
      | some pa => some ((xfetch x rip).2.2.2 pa)
      | none => none := by
    intro x; unfold fetchStep
    generalize xfetch x rip = y
    rcases y with ⟨_ | pa, tl, c, mm⟩ <;> rfl
  rw [fs, fs, e]
  cases ho : (xfetch s rip).1 with
  | none => rfl
  | some p =>
    dsimp only
    have r := fetch_reach h ho
    rw [(xfetch_read_cong h.live h.psc n ag rip p).resolve_right (reach_not_table r),
      (xfetch_mem h rip p).resolve_right (reach_not_table r)]
    exact congrArg some (off p (reach_not_residue r))

/-! ## Supervisor fills with the walk's A/D memory writes -/

open Backend.X64 Backend.X64.Dispatch BootPair BootInterrupt
open ServicePilotCallerReady (fill fill_keep)
open ServicePilotSupContext (supM ctxFill lows fill_hit fill_safe)
open ServicePilotContextB (sup)
open BootInterrupt (Context)

/-- A supervisor miss that commits both the TLB fill and the walk's A/D writes. -/
def fillAD (s : MSt) (va : Nat) (wr : Bool) : MSt :=
  { s with tlb := (xmiss s va wr).2.1, mem := (xmiss s va wr).2.2.2 }

theorem fillAD_same (s : MSt) (va : Nat) (wr : Bool) : SameMem (fillAD s va wr).mem s.mem :=
  xmiss_same s va wr

theorem fillAD_live {b : ByteArray} {t : Tenant} {s : MSt} (live : Live b t s) (va : Nat)
    (wr : Bool) : Live b t (fillAD s va wr) :=
  ⟨live.certified, tables_preserved live.tables (fillAD_same s va wr), live.activeRoot⟩

/-- `Hit` does not read memory: the `fillAD` and `fill` views agree on it. -/
theorem fillAD_hit_iff (s : MSt) (va : Nat) (wr : Bool) (a : Nat) (w : Bool) :
    Low.Hit (fillAD s va wr) a w ↔ Low.Hit (fill s va wr) a w := Iff.rfl

theorem fillAD_of_fill {s : MSt} {va : Nat} {wr : Bool} {a : Nat} {w : Bool}
    (h : Low.Hit (fill s va wr) a w) : Low.Hit (fillAD s va wr) a w := h

theorem fillAD_safe {t : Tenant} {s : MSt} {va : Nat} {wr : Bool}
    (h : BootCache.Safe t (fill s va wr)) : BootCache.Safe t (fillAD s va wr) :=
  ⟨h.globals, h.localFrame⟩

theorem fillAD_keep {s : MSt} {a va : Nat} {w wr : Bool} (h : Low.Hit s a w)
    (ne : vpn a ≠ vpn va) : Low.Hit (fillAD s va wr) a w := fill_keep h ne

/-- The four fills of `ctxFill`, each committing its A/D writes and walking the
memory left by the previous one. -/
def ctxFillAD (i : Bool) (m : MSt) : MSt :=
  fillAD (fillAD (fillAD (fillAD m (BootWrapped.stack i) true) (8*slot false) true)
    (8*slot true) true) (8*result) true

/-- `prime` with A/D memory writes kept: TLB and memory both from `ctxFillAD`. -/
def primeAD (i : Bool) (x : XSt) : XSt :=
  let c := ctxFillAD i (supM x.m)
  { x with m := { x.m with tlb := c.tlb, mem := c.mem } }

theorem sup_primeAD (i : Bool) (x : XSt) : (sup (primeAD i x)).m = ctxFillAD i (supM x.m) := rfl

/-- The memory differs from the original only in A/D bits. -/
theorem ctxFillAD_same (i : Bool) (m : MSt) : SameMem (ctxFillAD i m).mem m.mem := by
  have h1 := fillAD_same m (BootWrapped.stack i) true
  have h2 := fillAD_same (fillAD m (BootWrapped.stack i) true) (8*slot false) true
  have h3 := fillAD_same (fillAD (fillAD m (BootWrapped.stack i) true) (8*slot false) true)
    (8*slot true) true
  have h4 := fillAD_same (fillAD (fillAD (fillAD m (BootWrapped.stack i) true) (8*slot false) true)
    (8*slot true) true) (8*result) true
  exact h4.trans (h3.trans (h2.trans h1))

theorem primeAD_same (i : Bool) (x : XSt) : SameMem (primeAD i x).m.mem x.m.mem :=
  ctxFillAD_same i (supM x.m)

theorem ctxFillAD_context {b : ByteArray} {t : Tenant} {m : MSt} (live : Live b t m)
    (cold : ∀ k key, m.psc (pcid m) k key = none) (cpl : m.cpl ≠ 3) (i : Bool) (x : XSt)
    (hx : x.m = ctxFillAD i m) : Context x i := by
  obtain ⟨l0, l1, l2, l3⟩ := lows i
  have v1 : vpn (BootWrapped.stack i) ≠ vpn (8*slot false) := by cases i <;> decide
  have v2 : vpn (BootWrapped.stack i) ≠ vpn (8*slot true) := by cases i <;> decide
  have v3 : vpn (BootWrapped.stack i) ≠ vpn (8*result) := by cases i <;> decide
  have v4 : vpn (8*slot false) ≠ vpn (8*slot true) := by decide
  have v5 : vpn (8*slot false) ≠ vpn (8*result) := by decide
  have v6 : vpn (8*slot true) ≠ vpn (8*result) := by decide
  have f1 := fillAD_live live (BootWrapped.stack i) true
  have f2 := fillAD_live f1 (8*slot false) true
  have f3 := fillAD_live f2 (8*slot true) true
  refine ⟨fun w => ?_, fun j w => ?_, fun w => ?_⟩ <;> rw [hx]
  · exact fillAD_keep (fillAD_keep (fillAD_keep (fillAD_of_fill (fill_hit live cold cpl l0 w)) v1) v2) v3
  · cases j
    · exact fillAD_keep (fillAD_keep (fillAD_of_fill (fill_hit f1 cold cpl l1 w)) v4) v5
    · exact fillAD_keep (fillAD_of_fill (fill_hit f2 cold cpl l2 w)) v6
  · exact fillAD_of_fill (fill_hit f3 cold cpl l3 w)

/-- `Ready` survives the fills with A/D writes: tables stay realized (A/D bits
only), PSC soundness transfers along `SameMem`, and the new TLB entries are
supervisor, non-global, under the active PCID. -/
theorem primeAD_ready {b : ByteArray} {t : Tenant} {x : XSt} (h : BootCacheWalk.Ready b t x.m)
    (cold : ∀ k key, x.m.psc (pcid x.m) k key = none) (i : Bool) :
    BootCacheWalk.Ready b t (primeAD i x).m := by
  obtain ⟨l0, l1, l2, l3⟩ := lows i
  have cpl : (supM x.m).cpl ≠ 3 := by simp [supM]
  have live : Live b t (supM x.m) := ⟨h.live.certified, h.live.tables, h.live.activeRoot⟩
  have safe : BootCache.Safe t (supM x.m) := ⟨h.tlb.globals, h.tlb.localFrame⟩
  have f1 := fillAD_live live (BootWrapped.stack i) true
  have f2 := fillAD_live f1 (8*slot false) true
  have f3 := fillAD_live f2 (8*slot true) true
  have s1 : BootCache.Safe t (fillAD (supM x.m) (BootWrapped.stack i) true) :=
    fillAD_safe (fill_safe live cold cpl l0 safe)
  have s2 : BootCache.Safe t (fillAD (fillAD (supM x.m) (BootWrapped.stack i) true)
      (8*slot false) true) := fillAD_safe (fill_safe f1 cold cpl l1 ⟨s1.globals, s1.localFrame⟩)
  have s3 : BootCache.Safe t (fillAD (fillAD (fillAD (supM x.m) (BootWrapped.stack i) true)
      (8*slot false) true) (8*slot true) true) := fillAD_safe (fill_safe f2 cold cpl l2 ⟨s2.globals, s2.localFrame⟩)
  have s4 : BootCache.Safe t (ctxFillAD i (supM x.m)) :=
    fillAD_safe (fill_safe f3 cold cpl l3 ⟨s3.globals, s3.localFrame⟩)
  have l4 := fillAD_live f3 (8*result) true
  exact ⟨⟨h.live.certified, l4.tables, h.live.activeRoot⟩,
    pscSound_same h.psc (primeAD_same i x) rfl rfl, ⟨s4.globals, s4.localFrame⟩, h.user⟩

/-- `Context (sup _) i` with the A/D writes kept. -/
theorem primeAD_context {b : ByteArray} {t : Tenant} {x : XSt} (h : BootCacheWalk.Ready b t x.m)
    (cold : ∀ k key, x.m.psc (pcid x.m) k key = none) (i : Bool) :
    Context (sup (primeAD i x)) i :=
  ctxFillAD_context (m := supM x.m) ⟨h.live.certified, h.live.tables, h.live.activeRoot⟩ cold
    (by simp [supM]) i _ (sup_primeAD i x)

/-- `primeAD` leaves PSC, CR3 and CPL unchanged, so a cold PSC stays cold. -/
theorem primeAD_cold (i : Bool) (x : XSt) : (primeAD i x).m.psc = x.m.psc ∧
    (primeAD i x).m.cr3 = x.m.cr3 ∧ (primeAD i x).m.cpl = x.m.cpl := ⟨rfl, rfl, rfl⟩

end FormLang.Architecture.ServicePilotFetchResidue
