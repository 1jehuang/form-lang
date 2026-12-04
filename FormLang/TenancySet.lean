/-!
# Set-indexed caches and a PCID-tagged TLB

Generalizes `TenancyHw.lean`: the cache has `n` sets (direct mapped, set `a % n`),
and the TLB has `n` sets whose entries are tagged with the running tenant (PCID).

* `flush_ni` and `flush_cost_exact`: the flushing kernel is noninterfering with
  timing included, and every own access costs exactly `π` plus a cold access.
* `pcid_not_enough`: PCID tags alone (no flush) leak through set conflicts.
* `cache_flush_necessary`, `tlb_flush_necessary`: when two tenants own addresses in
  the same set, every noninterfering memory-free switch flushes the cache and the
  (PCID-tagged) TLB.
* `colored_ni`, `colored_price_zero`: if ownership follows set colors (page
  coloring), the switch with no code at all is noninterfering with timing included
  and costs nothing; the warm cache is kept. So the isolation price is `0` under
  coloring and the flush otherwise.
-/

namespace FormLang.Tenancy.SetHw

structure C where
  instr : Nat
  cmiss : Nat
  tmiss : Nat
  flush : Nat
deriving DecidableEq, Repr

instance : Add C := ⟨fun a b => ⟨a.instr + b.instr, a.cmiss + b.cmiss, a.tmiss + b.tmiss, a.flush + b.flush⟩⟩
instance : OfNat C 0 := ⟨⟨0, 0, 0, 0⟩⟩

@[simp] theorem add_instr (a b : C) : (a + b).instr = a.instr + b.instr := rfl
@[simp] theorem add_cmiss (a b : C) : (a + b).cmiss = a.cmiss + b.cmiss := rfl
@[simp] theorem add_tmiss (a b : C) : (a + b).tmiss = a.tmiss + b.tmiss := rfl
@[simp] theorem add_flush (a b : C) : (a + b).flush = a.flush + b.flush := rfl

theorem C.ext' {a b : C} (h1 : a.instr = b.instr) (h2 : a.cmiss = b.cmiss)
    (h3 : a.tmiss = b.tmiss) (h4 : a.flush = b.flush) : a = b := by
  cases a; cases b; simp_all

inductive I | ld (a : Nat) | st (a v : Nat) | fc | ft | nop

structure S (Tn : Type) where
  mem : Nat → Nat
  cache : Nat → Option Nat
  tlb : Nat → Option (Tn × Nat)

def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

variable {Tn : Type} [DecidableEq Tn] (n : Nat)

def acc (u : Tn) (a : Nat) (s : S Tn) : C :=
  ⟨1, if s.cache (a % n) = some a then 0 else 1, if s.tlb (a % n) = some (u, a) then 0 else 1, 0⟩

def ex1 (u : Tn) : I → S Tn → S Tn × C
  | .ld a, s => (⟨s.mem, upd s.cache (a % n) (some a), upd s.tlb (a % n) (some (u, a))⟩, acc n u a s)
  | .st a v, s => (⟨upd s.mem a v, upd s.cache (a % n) (some a), upd s.tlb (a % n) (some (u, a))⟩, acc n u a s)
  | .fc, s => ({ s with cache := fun _ => none }, ⟨1, 0, 0, 1⟩)
  | .ft, s => ({ s with tlb := fun _ => none }, ⟨1, 0, 0, 1⟩)
  | .nop, s => (s, ⟨1, 0, 0, 0⟩)

def exL (u : Tn) : List I → S Tn → S Tn × C
  | [], s => (s, 0)
  | i :: is, s => let r := ex1 n u i s; let r2 := exL u is r.1; (r2.1, r.2 + r2.2)

inductive Op | ld (a : Nat) | st (a v : Nat)
deriving DecidableEq

def Op.addr : Op → Nat | .ld a => a | .st a _ => a
def Op.raw : Op → I | .ld a => .ld a | .st a v => .st a v

variable (own : Nat → Tn)

def step (pre : List I) (u : Tn) (o : Op) (s : S Tn) : S Tn × Nat × C :=
  let r := exL n u pre s
  if own o.addr = u then
    let r2 := ex1 n u o.raw r.1
    (r2.1, r.1.mem o.addr, r.2 + r2.2)
  else (r.1, 0, r.2 + ⟨1, 0, 0, 0⟩)

def obs (pre : List I) (u : Tn) : List (Tn × Op) → S Tn → List (Nat × C)
  | [], _ => []
  | (v, o) :: t, s =>
    let r := step n own pre v o s
    (if v = u then [(r.2.1, r.2.2)] else []) ++ obs pre u t r.1

def purge (u : Tn) (t : List (Tn × Op)) : List (Tn × Op) := t.filter (fun p => p.1 = u)

/-- Noninterference with timing included, for a fixed switch code. -/
def NI (pre : List I) : Prop := ∀ u t s, obs n own pre u t s = obs n own pre u (purge u t) s

/-- Generic transfer: a relation preserved by others' steps and by own steps (with
equal outputs) yields equal observations against the purged trace. -/
theorem obs_rel (pre : List I) (R : Tn → S Tn → S Tn → Prop) (u : Tn)
    (hother : ∀ v o s s', v ≠ u → R u s s' → R u (step n own pre v o s).1 s')
    (hself : ∀ o s s', R u s s' → (step n own pre u o s).2 = (step n own pre u o s').2 ∧
        R u (step n own pre u o s).1 (step n own pre u o s').1) :
    ∀ t s s', R u s s' → obs n own pre u t s = obs n own pre u (purge u t) s' := by
  intro t
  induction t with
  | nil => intro _ _ _; rfl
  | cons p t ih =>
    intro s s' h
    obtain ⟨v, o⟩ := p
    by_cases hv : v = u
    · subst hv
      obtain ⟨e, h'⟩ := hself o s s' h
      simp only [obs, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
      rw [e]; exact congrArg _ (ih _ _ h')
    · simp only [obs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
      exact ih _ _ (hother v o s s' hv h)

/-! ## The flushing kernel -/

def kpre : List I := [.fc, .ft]
def π : C := ⟨2, 0, 0, 2⟩

def Rf (u : Tn) (s s' : S Tn) : Prop := ∀ a, own a = u → s.mem a = s'.mem a

theorem kpre_run (u : Tn) (s : S Tn) :
    exL n u kpre s = (⟨s.mem, fun _ => none, fun _ => none⟩, ⟨2, 0, 0, 2⟩) := rfl

theorem raw_mem (u : Tn) (o : Op) (s : S Tn) (a : Nat) (h : a ≠ o.addr) :
    (ex1 n u o.raw s).1.mem a = s.mem a := by
  cases o <;> simp_all [Op.raw, ex1, upd, Op.addr]

theorem flush_ni : NI n own kpre := by
  intro u t s
  refine obs_rel n own kpre (Rf own) u ?_ ?_ t s s (fun _ _ => rfl)
  · intro v o s s' hv h a ha
    simp only [step, kpre_run]
    split
    · rename_i ho
      rw [raw_mem n v o _ a (fun e => hv (ho ▸ e ▸ ha))]; exact h a ha
    · exact h a ha
  · intro o s s' h
    simp only [step, kpre_run]
    split
    · rename_i ho
      refine ⟨?_, fun a ha => ?_⟩
      · have hm := h _ ho; cases o <;> simp_all [Op.addr, Op.raw, ex1, acc]
      · by_cases e : a = o.addr
        · subst e; cases o <;> simp [Op.raw, ex1, upd, Op.addr] <;> exact h _ ha
        · rw [raw_mem n u o _ a e, raw_mem n u o _ a e]; exact h a ha
    · exact ⟨rfl, h⟩

/-- Each own access under the flushing kernel costs exactly `π` plus a cold access. -/
theorem flush_cost_exact (u : Tn) (o : Op) (s : S Tn) (h : own o.addr = u) :
    (step n own kpre u o s).2.2 = π + ⟨1, 1, 1, 0⟩ := by
  simp only [step, kpre_run, h, ↓reduceIte]
  cases o <;> rfl

/-! ## PCID alone is not enough -/

/-- Tenants `true` (owns 0) and `false` (owns 1), one set: with PCID tags and no
flush, `false` sees whether `true` ran. -/
theorem pcid_not_enough : ¬ NI 1 (fun a => decide (a = 0)) [] := by
  intro h
  have := h false [(false, .ld 1), (true, .ld 0), (false, .ld 1)] ⟨fun _ => 0, fun _ => none, fun _ => none⟩
  revert this; decide

/-! ## Page coloring: price zero -/

def Rc (col : Nat → Tn) (u : Tn) (s s' : S Tn) : Prop :=
  (∀ a, own a = u → s.mem a = s'.mem a) ∧
  (∀ i, col i = u → s.cache i = s'.cache i ∧ s.tlb i = s'.tlb i)

/-- **Colored partitions need no switch code**: if every address's owner is the color
of its set, the empty switch is noninterfering with timing included. -/
theorem colored_ni (col : Nat → Tn) (hcol : ∀ a, own a = col (a % n)) : NI n own [] := by
  intro u t s
  refine obs_rel n own [] (Rc own col) u ?_ ?_ t s s ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · intro v o s s' hv h
    simp only [step, exL]
    split
    · rename_i ho
      have hne : ∀ i, col i = u → i ≠ o.addr % n := fun i hi e => hv (ho ▸ hcol _ ▸ e ▸ hi)
      refine ⟨fun a ha => ?_, fun i hi => ?_⟩
      · rw [raw_mem n v o _ a (fun e => hv (ho ▸ e ▸ ha))]; exact h.1 a ha
      · have := hne i hi
        cases o <;> simp [Op.raw, ex1, upd, Op.addr] at this ⊢ <;> simp [this, h.2 i hi]
    · exact h
  · intro o s s' h
    simp only [step, exL]
    split
    · rename_i ho
      have hc : col (o.addr % n) = u := (hcol _).symm.trans ho
      have e1 := (h.2 _ hc).1
      have e2 := (h.2 _ hc).2
      refine ⟨?_, fun a ha => ?_, fun i hi => ?_⟩
      · have hm := h.1 _ ho; cases o <;> simp_all [Op.raw, ex1, acc, Op.addr]
      · by_cases e : a = o.addr
        · subst e; cases o <;> simp [Op.raw, ex1, upd, Op.addr] <;> exact h.1 _ ha
        · rw [raw_mem n u o _ a e, raw_mem n u o _ a e]; exact h.1 a ha
      · have := h.2 i hi
        cases o <;> simp [Op.raw, ex1, upd] <;> split <;> simp [this]
    · exact ⟨rfl, h⟩

/-- Under coloring the switch costs nothing: an own access costs exactly the raw
access on the (warm, private) sets. -/
theorem colored_price_zero (u : Tn) (o : Op) (s : S Tn) (h : own o.addr = u) :
    (step n own [] u o s).2.2 = 0 + (ex1 n u o.raw s).2 := by
  simp [step, exL, h]

/-! ## Flush necessity with sets and PCID -/

def MemFree (is : List I) : Prop := ∀ i ∈ is, i = .fc ∨ i = .ft ∨ i = .nop

theorem tm_memfree (u : Tn) (y : Nat) : ∀ (is : List I) (s : S Tn), MemFree is → .ft ∉ is →
    (exL n u (is ++ [.ld y]) s).2.tmiss = if s.tlb (y % n) = some (u, y) then 0 else 1
  | [], s, _, _ => by
    by_cases h : s.tlb (y % n) = some (u, y) <;> simp [exL, ex1, acc, h] <;> rfl
  | i :: is, s, hm, hf => by
    have hi := hm i List.mem_cons_self
    have ih := tm_memfree u y is
    have hm' : MemFree is := fun j hj => hm j (List.mem_cons_of_mem _ hj)
    have hf' : .ft ∉ is := fun h => hf (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, exL, add_tmiss]
    rcases hi with rfl | rfl | rfl
    · rw [ih _ hm' hf']; by_cases h : s.tlb (y % n) = some (u, y) <;> simp [ex1, h]
    · exact absurd List.mem_cons_self hf
    · rw [ih _ hm' hf']; by_cases h : s.tlb (y % n) = some (u, y) <;> simp [ex1, h]

theorem cm_memfree (u : Tn) (y : Nat) : ∀ (is : List I) (s : S Tn), MemFree is → .fc ∉ is →
    (exL n u (is ++ [.ld y]) s).2.cmiss = if s.cache (y % n) = some y then 0 else 1
  | [], s, _, _ => by
    by_cases h : s.cache (y % n) = some y <;> simp [exL, ex1, acc, h] <;> rfl
  | i :: is, s, hm, hf => by
    have hi := hm i List.mem_cons_self
    have ih := cm_memfree u y is
    have hm' : MemFree is := fun j hj => hm j (List.mem_cons_of_mem _ hj)
    have hf' : .fc ∉ is := fun h => hf (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, exL, add_cmiss]
    rcases hi with rfl | rfl | rfl
    · exact absurd List.mem_cons_self hf
    · rw [ih _ hm' hf']; by_cases h : s.cache (y % n) = some y <;> simp [ex1, h]
    · rw [ih _ hm' hf']; by_cases h : s.cache (y % n) = some y <;> simp [ex1, h]

theorem exL_append (u : Tn) (xs ys : List I) (s : S Tn) :
    exL n u (xs ++ ys) s = ((exL n u ys (exL n u xs s).1).1, (exL n u xs s).2 + (exL n u ys (exL n u xs s).1).2) := by
  induction xs generalizing s with
  | nil => simp only [List.nil_append, exL]; refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp <;> rfl
  | cons i xs ih =>
    simp only [List.cons_append, exL, ih]
    refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp <;> omega

theorem step_cost (pre : List I) (u : Tn) (a : Nat) (s : S Tn) (h : own a = u) :
    (step n own pre u (.ld a) s).2.2 = (exL n u (pre ++ [.ld a]) s).2 := by
  simp only [step, Op.addr, h, ↓reduceIte, exL_append, exL]
  refine C.ext' ?_ ?_ ?_ ?_ <;> simp <;> rfl

theorem two_traces (pre : List I) (hni : NI n own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (s : S Tn) :
    (exL n B (pre ++ [.ld y]) (step n own pre A (.ld x) (step n own pre B (.ld y) s).1).1).2 =
    (exL n B (pre ++ [.ld y]) (step n own pre B (.ld y) s).1).2 := by
  have e := hni B [(B, .ld y), (A, .ld x), (B, .ld y)] s
  have hp : purge B [(B, .ld y), (A, .ld x), (B, .ld y)] = [(B, .ld y), (B, .ld y)] := by
    simp [purge, hAB]
  rw [hp] at e
  simp only [obs, ↓reduceIte, hAB, List.singleton_append, List.nil_append, List.append_nil,
    List.cons.injEq, true_and, Prod.mk.injEq] at e
  rw [step_cost n own pre B _ _ hy, step_cost n own pre B _ _ hy] at e
  exact e.1.2

theorem after_ld (pre : List I) (u : Tn) (a : Nat) (s : S Tn) (h : own a = u) :
    (step n own pre u (.ld a) s).1.cache (a % n) = some a ∧
    (step n own pre u (.ld a) s).1.tlb (a % n) = some (u, a) := by
  simp [step, Op.addr, h, Op.raw, ex1, upd]

/-- **PCID-tagged TLB flush is necessary** for a memory-free switch when two tenants
share a TLB set. -/
theorem tlb_flush_necessary (pre : List I) (hni : NI n own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (hset : x % n = y % n) (s : S Tn)
    (hm : MemFree pre) : .ft ∈ pre := by
  refine Classical.byContradiction fun hf => ?_
  have e := congrArg C.tmiss (two_traces n own pre hni A B hAB x y hx hy s)
  rw [tm_memfree n B y _ _ hm hf, tm_memfree n B y _ _ hm hf,
    (after_ld n own pre B y _ hy).2, ← hset, (after_ld n own pre A x _ hx).2] at e
  have : (A, x) ≠ (B, y) := fun h => hAB (Prod.mk.inj h).1
  simp [this] at e

/-- **Cache flush is necessary** for a memory-free switch when two tenants own
different addresses in the same set. -/
theorem cache_flush_necessary (pre : List I) (hni : NI n own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (hset : x % n = y % n) (s : S Tn)
    (hm : MemFree pre) : .fc ∈ pre := by
  have hxy : x ≠ y := fun h => hAB (hx ▸ hy ▸ h ▸ rfl)
  refine Classical.byContradiction fun hf => ?_
  have e := congrArg C.cmiss (two_traces n own pre hni A B hAB x y hx hy s)
  rw [cm_memfree n B y _ _ hm hf, cm_memfree n B y _ _ hm hf,
    (after_ld n own pre B y _ hy).1, ← hset, (after_ld n own pre A x _ hx).1] at e
  simp [hxy] at e

end FormLang.Tenancy.SetHw
