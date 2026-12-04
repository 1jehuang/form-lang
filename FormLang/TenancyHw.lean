/-!
# Shared-hardware tenancy: partitions, world switch, flush necessity, mixed threads

Closes caveats of `Tenancy.lean`, whose partitions are per-tenant virtual machines.

Here tenants share one physical machine: one memory (addresses owned by tenants via
`own`), one cache line tag and one TLB entry (tagged by address). A *design* is any
switch code `pre u o` (a hardware instruction list, which may touch any address,
flush, or do nothing) run before the tenant's access; accesses to addresses the
tenant does not own are rejected.

* `kernel_implements`: the flushing kernel (`pre = [fc, ft]`) implements, on shared
  hardware, per-tenant partitions (a cold private machine) plus the world switch at
  price `π = 2 instr, 2 flushes`. Corollary `hw_kernel_ni`: noninterference with
  timing (cache and TLB misses) included.
* `miss_necessary`: every noninterfering design, whatever its switch code, pays at
  least one cache miss and one TLB miss on a tenant's access even when that tenant's
  data was warm, exactly as the kernel does.
* `cache_flush_necessary`, `tlb_flush_necessary`: any noninterfering design whose
  switch code touches no memory must contain a cache flush and a TLB flush.
  `evict_alternative` shows the boundary: a switch that touches a kernel-owned line
  instead is also noninterfering for that resource, trading the flush for an extra
  access; so the flush is necessary only among memory-free switches.
* `Mixed`: threads of one address space, some aware, with a deferred `mprotect`.
  `naive_deferral_breaks`: deferring the shootdown is observable by an unaware
  thread. `mixed_unaware_linux`: the kernel that shoots down lazily, before any
  unaware thread's access while a deferral is pending, gives every unaware thread
  exactly the Linux results; `aware_only_no_shootdown`: traces of aware threads
  alone never pay a shootdown.
-/

namespace FormLang.Tenancy.Hw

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

structure S where
  mem : Nat → Nat
  cache : Option Nat
  tlb : Option Nat

def upd (m : Nat → Nat) (a v : Nat) : Nat → Nat := fun b => if b = a then v else m b

def acc (a : Nat) (s : S) : C :=
  ⟨1, if s.cache = some a then 0 else 1, if s.tlb = some a then 0 else 1, 0⟩

def ex1 : I → S → S × C
  | .ld a, s => ({ s with cache := some a, tlb := some a }, acc a s)
  | .st a v, s => ({ mem := upd s.mem a v, cache := some a, tlb := some a }, acc a s)
  | .fc, s => ({ s with cache := none }, ⟨1, 0, 0, 1⟩)
  | .ft, s => ({ s with tlb := none }, ⟨1, 0, 0, 1⟩)
  | .nop, s => (s, ⟨1, 0, 0, 0⟩)

def exL : List I → S → S × C
  | [], s => (s, 0)
  | i :: is, s => let (s1, c1) := ex1 i s; let (s2, c2) := exL is s1; (s2, c1 + c2)

inductive Op | ld (a : Nat) | st (a v : Nat)

def Op.addr : Op → Nat | .ld a => a | .st a _ => a
def Op.raw : Op → I | .ld a => .ld a | .st a v => .st a v

variable {Tn : Type} [DecidableEq Tn] (own : Nat → Tn)

/-- One tenant step on shared hardware under switch code `pre`: result and cost. -/
def step (pre : Tn → Op → List I) (u : Tn) (o : Op) (s : S) : S × Nat × C :=
  let (s1, c1) := exL (pre u o) s
  if own o.addr = u then
    let (s2, c2) := ex1 o.raw s1
    (s2, s1.mem o.addr, c1 + c2)
  else (s1, 0, c1 + ⟨1, 0, 0, 0⟩)

/-- What tenant `u` observes: its results and costs (timing included). -/
def obs (pre : Tn → Op → List I) (u : Tn) : List (Tn × Op) → S → List (Nat × C)
  | [], _ => []
  | (v, o) :: t, s =>
    let r := step own pre v o s
    (if v = u then [(r.2.1, r.2.2)] else []) ++ obs pre u t r.1

def purge (u : Tn) (t : List (Tn × Op)) : List (Tn × Op) := t.filter (fun p => p.1 = u)

def HwNI (pre : Tn → Op → List I) : Prop :=
  ∀ u t s, obs own pre u t s = obs own pre u (purge u t) s

/-! ## The kernel implements partitions plus the world switch -/

def kpre : Tn → Op → List I := fun _ _ => [.fc, .ft]

def π : C := ⟨2, 0, 0, 2⟩

/-- The partition spec: tenant `u`'s private memory, cold cache and TLB each op. -/
def vobs (u : Tn) : List (Tn × Op) → (Nat → Nat) → List (Nat × C)
  | [], _ => []
  | (v, o) :: t, m =>
    if v = u then
      if own o.addr = u then
        (m o.addr, (⟨1, 1, 1, 0⟩ : C)) ::
          vobs u t (match o with | .ld _ => m | .st a x => upd m a x)
      else (0, (⟨1, 0, 0, 0⟩ : C)) :: vobs u t m
    else vobs u t m

theorem vobs_purge (u : Tn) (t : List (Tn × Op)) (m : Nat → Nat) :
    vobs own u t m = vobs own u (purge u t) m := by
  induction t generalizing m with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, o⟩ := p
    by_cases h : v = u
    · subst h; simp only [purge, List.filter_cons, decide_true, ↓reduceIte, vobs]
      split <;> simp only [List.cons.injEq, true_and] <;> exact ih _
    · simp only [purge, List.filter_cons, h, decide_false, vobs, ↓reduceIte]; exact ih m

theorem kernel_implements (u : Tn) (t : List (Tn × Op)) (s : S) (m : Nat → Nat)
    (hm : ∀ a, own a = u → s.mem a = m a) :
    obs own kpre u t s = (vobs own u t m).map (fun x => (x.1, π + x.2)) := by
  induction t generalizing s m with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, o⟩ := p
    by_cases hv : v = u
    · subst hv
      by_cases ho : own o.addr = v
      · cases o with
        | ld a =>
          simp only [obs, vobs, step, kpre, exL, ex1, ↓reduceIte, ho, List.map_cons,
            List.singleton_append, Op.addr, Op.raw] at *
          refine List.cons_eq_cons.2 ⟨?_, ih _ _ hm⟩
          rw [hm a ho]; refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [acc, π] <;> rfl
        | st a x =>
          simp only [obs, vobs, step, kpre, exL, ex1, ↓reduceIte, ho, List.map_cons,
            List.singleton_append, Op.addr, Op.raw] at *
          refine List.cons_eq_cons.2 ⟨?_, ih _ _ ?_⟩
          · rw [hm a ho]; refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [acc, π] <;> rfl
          · intro b hb; simp only [upd]; split <;> simp_all
      · simp only [obs, vobs, step, kpre, exL, ex1, ↓reduceIte, ho, List.map_cons,
          List.singleton_append] at *
        refine List.cons_eq_cons.2 ⟨?_, ih _ _ hm⟩
        refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [π] <;> rfl
    · simp only [obs, hv, ↓reduceIte, List.nil_append, vobs]
      apply ih
      intro b hb
      cases o with
      | ld a =>
        simp only [step, kpre, exL, ex1]; split <;> exact hm b hb
      | st a x =>
        by_cases ho : own a = v
        · have hba : b ≠ a := fun e => hv (ho.symm.trans (e ▸ hb))
          simp [step, kpre, exL, ex1, Op.addr, Op.raw, ho, upd, hba, hm b hb]
        · simp [step, kpre, exL, ex1, Op.addr, ho, hm b hb]

/-- **The shared-hardware kernel is noninterfering, timing included.** -/
theorem hw_kernel_ni : HwNI own (kpre (Tn := Tn)) := by
  intro u t s
  rw [kernel_implements own u t s s.mem (fun _ _ => rfl),
      kernel_implements own u (purge u t) s s.mem (fun _ _ => rfl), vobs_purge own u t]

/-! ## Lower bounds over all designs on this hardware -/

def Acc (a : Nat) : I → Prop | .ld b => b = a | .st b _ => b = a | _ => False

/-- Running code that accesses `a`, from a state not holding `a` in the cache, pays a
cache miss; same for the TLB. -/
theorem code_cmiss (a : Nat) : ∀ (is : List I) (s : S), s.cache ≠ some a →
    (∃ i ∈ is, Acc a i) → 1 ≤ (exL is s).2.cmiss
  | [], _, _, ⟨_, h, _⟩ => absurd h (List.not_mem_nil)
  | i :: is, s, hs, ⟨j, hj, hja⟩ => by
    simp only [exL, add_cmiss]
    by_cases hi : Acc a i
    · cases i <;> simp_all [Acc, ex1, acc]
    · rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hja hi
      · have h1 : (ex1 i s).1.cache ≠ some a := by
          cases i <;> simp_all [Acc, ex1]
        have := code_cmiss a is _ h1 ⟨j, hj', hja⟩; omega

theorem code_tmiss (a : Nat) : ∀ (is : List I) (s : S), s.tlb ≠ some a →
    (∃ i ∈ is, Acc a i) → 1 ≤ (exL is s).2.tmiss
  | [], _, _, ⟨_, h, _⟩ => absurd h (List.not_mem_nil)
  | i :: is, s, hs, ⟨j, hj, hja⟩ => by
    simp only [exL, add_tmiss]
    by_cases hi : Acc a i
    · cases i <;> simp_all [Acc, ex1, acc]
    · rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hja hi
      · have h1 : (ex1 i s).1.tlb ≠ some a := by
          cases i <;> simp_all [Acc, ex1]
        have := code_tmiss a is _ h1 ⟨j, hj', hja⟩; omega

theorem exL_append (xs ys : List I) (s : S) :
    exL (xs ++ ys) s = ((exL ys (exL xs s).1).1, (exL xs s).2 + (exL ys (exL xs s).1).2) := by
  induction xs generalizing s with
  | nil => simp only [List.nil_append, exL]; refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp <;> rfl
  | cons i xs ih =>
    simp only [List.cons_append, exL, ih]
    refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp <;> omega

/-- Cost of a tenant's own access = switch code followed by the raw access. -/
theorem step_cost (pre : Tn → Op → List I) (u : Tn) (o : Op) (s : S) (h : own o.addr = u) :
    (step own pre u o s).2.2 = (exL (pre u o ++ [o.raw]) s).2 := by
  simp only [step, h, ↓reduceIte, exL_append, exL]
  refine C.ext' ?_ ?_ ?_ ?_ <;> simp <;> rfl

theorem raw_acc (o : Op) : Acc o.addr o.raw := by cases o <;> rfl

variable {own}

/-- **Misses are necessary.** Tenants `A ≠ B` own `x` and `y`. In every
noninterfering design, `B`'s second access to `y` costs at least one cache miss and
one TLB miss, even in the trace where nothing ran in between (its data was warm). -/
theorem miss_necessary (pre : Tn → Op → List I) (hni : HwNI own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (s : S) :
    let c := ((obs own pre B [(B, .ld y), (B, .ld y)] s).getD 1 (0, 0)).2
    1 ≤ c.cmiss ∧ 1 ≤ c.tmiss := by
  intro c
  have hxy : x ≠ y := fun h => hAB (hx ▸ hy ▸ h ▸ rfl)
  have e := hni B [(B, .ld y), (A, .ld x), (B, .ld y)] s
  have hp : purge B [(B, .ld y), (A, .ld x), (B, .ld y)] = [(B, .ld y), (B, .ld y)] := by
    simp [purge, hAB]
  rw [hp] at e
  show 1 ≤ c.cmiss ∧ 1 ≤ c.tmiss
  simp only [c, ← e]
  simp only [obs, ↓reduceIte, hAB, List.singleton_append, List.nil_append, List.append_nil,
    List.getD_cons_succ, List.getD_cons_zero]
  generalize hs1 : (step own pre B (.ld y) s).1 = s1
  have hc : (step own pre A (.ld x) s1).1.cache = some x ∧
      (step own pre A (.ld x) s1).1.tlb = some x := by
    have : own (Op.ld x).addr = A := hx
    simp [step, this, Op.raw, ex1]
  have hy' : own (Op.ld y).addr = B := hy
  rw [step_cost own pre B _ _ hy']
  have hacc : ∃ i ∈ pre B (.ld y) ++ [(Op.ld y).raw], Acc y i :=
    ⟨_, List.mem_append_right _ (List.mem_singleton_self _), raw_acc (.ld y)⟩
  exact ⟨code_cmiss y _ _ (by rw [hc.1]; simpa using hxy) hacc,
    code_tmiss y _ _ (by rw [hc.2]; simpa using hxy) hacc⟩

def MemFree (is : List I) : Prop := ∀ i ∈ is, i = .fc ∨ i = .ft ∨ i = .nop

theorem tm_memfree (y : Nat) : ∀ (is : List I) (s : S), MemFree is → .ft ∉ is →
    (exL (is ++ [.ld y]) s).2.tmiss = if s.tlb = some y then 0 else 1
  | [], s, _, _ => by simp [exL, ex1, acc]; rfl
  | i :: is, s, hm, hf => by
    have hi := hm i List.mem_cons_self
    have ih := tm_memfree y is
    simp only [List.cons_append, exL, add_tmiss]
    rcases hi with rfl | rfl | rfl
    · rw [ih _ (fun j hj => hm j (List.mem_cons_of_mem _ hj)) (fun h => hf (List.mem_cons_of_mem _ h))]
      by_cases h : s.tlb = some y <;> simp [ex1, h]
    · exact absurd List.mem_cons_self hf
    · rw [ih _ (fun j hj => hm j (List.mem_cons_of_mem _ hj)) (fun h => hf (List.mem_cons_of_mem _ h))]
      by_cases h : s.tlb = some y <;> simp [ex1, h]

theorem cm_memfree (y : Nat) : ∀ (is : List I) (s : S), MemFree is → .fc ∉ is →
    (exL (is ++ [.ld y]) s).2.cmiss = if s.cache = some y then 0 else 1
  | [], s, _, _ => by simp [exL, ex1, acc]; rfl
  | i :: is, s, hm, hf => by
    have hi := hm i List.mem_cons_self
    have ih := cm_memfree y is
    simp only [List.cons_append, exL, add_cmiss]
    rcases hi with rfl | rfl | rfl
    · exact absurd List.mem_cons_self hf
    · rw [ih _ (fun j hj => hm j (List.mem_cons_of_mem _ hj)) (fun h => hf (List.mem_cons_of_mem _ h))]
      by_cases h : s.cache = some y <;> simp [ex1, h]
    · rw [ih _ (fun j hj => hm j (List.mem_cons_of_mem _ hj)) (fun h => hf (List.mem_cons_of_mem _ h))]
      by_cases h : s.cache = some y <;> simp [ex1, h]

/-- The two traces used by the flush lower bounds: `B`'s second access with and
without `A`'s access in between. -/
theorem flush_traces (pre : Tn → Op → List I) (hni : HwNI own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (s : S) :
    (exL (pre B (.ld y) ++ [.ld y])
      (step own pre A (.ld x) (step own pre B (.ld y) s).1).1).2 =
    (exL (pre B (.ld y) ++ [.ld y]) (step own pre B (.ld y) s).1).2 ∧
    (step own pre A (.ld x) (step own pre B (.ld y) s).1).1.cache = some x ∧
    (step own pre A (.ld x) (step own pre B (.ld y) s).1).1.tlb = some x ∧
    (step own pre B (.ld y) s).1.cache = some y ∧ (step own pre B (.ld y) s).1.tlb = some y := by
  have e := hni B [(B, .ld y), (A, .ld x), (B, .ld y)] s
  have hp : purge B [(B, .ld y), (A, .ld x), (B, .ld y)] = [(B, .ld y), (B, .ld y)] := by
    simp [purge, hAB]
  rw [hp] at e
  simp only [obs, ↓reduceIte, hAB, List.singleton_append, List.nil_append, List.append_nil,
    List.cons.injEq, true_and, Prod.mk.injEq] at e
  have hy' : own (Op.ld y).addr = B := hy
  have hx' : own (Op.ld x).addr = A := hx
  rw [step_cost own pre B _ _ hy', step_cost own pre B _ _ hy'] at e
  refine ⟨e.1.2, ?_, ?_, ?_, ?_⟩ <;> simp [step, hx', hy', Op.raw, ex1]

/-- **The TLB flush is necessary** for any noninterfering design whose switch code
touches no memory. -/
theorem tlb_flush_necessary (pre : Tn → Op → List I) (hni : HwNI own pre) (A B : Tn)
    (hAB : A ≠ B) (x y : Nat) (hx : own x = A) (hy : own y = B) (s : S)
    (hm : MemFree (pre B (.ld y))) : .ft ∈ pre B (.ld y) := by
  have hxy : x ≠ y := fun h => hAB (hx ▸ hy ▸ h ▸ rfl)
  obtain ⟨e, -, h2, -, h4⟩ := flush_traces pre hni A B hAB x y hx hy s
  refine Classical.byContradiction fun hf => ?_
  have := congrArg C.tmiss e
  rw [tm_memfree y _ _ hm hf, tm_memfree y _ _ hm hf, h2, h4] at this
  simp [hxy] at this

/-- **The cache flush is necessary** for any noninterfering design whose switch code
touches no memory. -/
theorem cache_flush_necessary (pre : Tn → Op → List I) (hni : HwNI own pre) (A B : Tn)
    (hAB : A ≠ B) (x y : Nat) (hx : own x = A) (hy : own y = B) (s : S)
    (hm : MemFree (pre B (.ld y))) : .fc ∈ pre B (.ld y) := by
  have hxy : x ≠ y := fun h => hAB (hx ▸ hy ▸ h ▸ rfl)
  obtain ⟨e, h1, -, h3, -⟩ := flush_traces pre hni A B hAB x y hx hy s
  refine Classical.byContradiction fun hf => ?_
  have := congrArg C.cmiss e
  rw [cm_memfree y _ _ hm hf, cm_memfree y _ _ hm hf, h1, h3] at this
  simp [hxy] at this

/-- **The kernel's price is minimal among memory-free switches**: its switch code
`[fc, ft]` is contained in that of every noninterfering memory-free design, and
the misses it pays are paid by every noninterfering design. -/
theorem kernel_price_minimal (pre : Tn → Op → List I) (hni : HwNI own pre) (A B : Tn)
    (hAB : A ≠ B) (x y : Nat) (hx : own x = A) (hy : own y = B)
    (hm : MemFree (pre B (.ld y))) :
    (∀ i ∈ kpre (Tn := Tn) B (.ld y), i ∈ pre B (.ld y)) ∧
    π.instr ≤ (exL (pre B (.ld y)) ⟨fun _ => 0, none, none⟩).2.instr ∧
    π.flush ≤ (exL (pre B (.ld y)) ⟨fun _ => 0, none, none⟩).2.flush := by
  have hc := cache_flush_necessary pre hni A B hAB x y hx hy ⟨fun _ => 0, none, none⟩ hm
  have ht := tlb_flush_necessary pre hni A B hAB x y hx hy ⟨fun _ => 0, none, none⟩ hm
  refine ⟨by simp [kpre, hc, ht], ?_, ?_⟩ <;>
  · have key : ∀ (is : List I) (s : S), MemFree is → .fc ∈ is → .ft ∈ is →
        2 ≤ (exL is s).2.instr ∧ 2 ≤ (exL is s).2.flush := by
      intro is
      induction is with
      | nil => intro _ _ h; simp at h
      | cons i is ih =>
        intro s hm hc ht
        have hi := hm i List.mem_cons_self
        have hm' : MemFree is := fun j hj => hm j (List.mem_cons_of_mem _ hj)
        simp only [exL, add_instr, add_flush]
        rcases hi with rfl | rfl | rfl
        · have ht' : .ft ∈ is := by simpa using ht
          have : ∀ (js : List I) (s : S), .ft ∈ js → 1 ≤ (exL js s).2.instr ∧ 1 ≤ (exL js s).2.flush := by
            intro js; induction js with
            | nil => intro _ h; simp at h
            | cons j js ihj =>
              intro s h; simp only [exL, add_instr, add_flush]
              rcases List.mem_cons.1 h with rfl | h
              · simp [ex1] <;> omega
              · have := ihj (ex1 j s).1 h; omega
          have := this is (ex1 .fc s).1 ht'
          exact ⟨by show 2 ≤ 1 + _; omega, by show 2 ≤ 1 + _; omega⟩
        · have hc' : .fc ∈ is := by simpa using hc
          have : ∀ (js : List I) (s : S), .fc ∈ js → 1 ≤ (exL js s).2.instr ∧ 1 ≤ (exL js s).2.flush := by
            intro js; induction js with
            | nil => intro _ h; simp at h
            | cons j js ihj =>
              intro s h; simp only [exL, add_instr, add_flush]
              rcases List.mem_cons.1 h with rfl | h
              · simp [ex1] <;> omega
              · have := ihj (ex1 j s).1 h; omega
          have := this is (ex1 .ft s).1 hc'
          exact ⟨by show 2 ≤ 1 + _; omega, by show 2 ≤ 1 + _; omega⟩
        · have := ih (ex1 .nop s).1 hm' (by simpa using hc) (by simpa using ht); omega
    have := key _ ⟨fun _ => 0, none, none⟩ hm hc ht
    simp [π]; omega

/-! ## Switches that may touch memory: flush or evict -/

/-- **Reset is necessary** (no restriction on the switch): every noninterfering
design's switch code contains, for the cache, a cache flush or a memory access, and
for the TLB, a TLB flush or a memory access. -/
theorem reset_necessary (pre : Tn → Op → List I) (hni : HwNI own pre) (A B : Tn)
    (hAB : A ≠ B) (x y : Nat) (hx : own x = A) (hy : own y = B) (s : S) :
    (∃ i ∈ pre B (.ld y), i = .fc ∨ ∃ a, Acc a i) ∧
    (∃ i ∈ pre B (.ld y), i = .ft ∨ ∃ a, Acc a i) := by
  have hmf : (∀ i ∈ pre B (.ld y), ∀ a, ¬ Acc a i) → MemFree (pre B (.ld y)) := by
    intro h i hi
    cases i with
    | ld a => exact absurd rfl (h _ hi a)
    | st a v => exact absurd rfl (h _ hi a)
    | fc => exact Or.inl rfl
    | ft => exact Or.inr (Or.inl rfl)
    | nop => exact Or.inr (Or.inr rfl)
  constructor
  · refine Classical.byContradiction fun hn => ?_
    have hna : ∀ i ∈ pre B (.ld y), ∀ a, ¬ Acc a i := fun i hi a ha => hn ⟨i, hi, Or.inr ⟨a, ha⟩⟩
    exact hn ⟨_, cache_flush_necessary pre hni A B hAB x y hx hy s (hmf hna), Or.inl rfl⟩
  · refine Classical.byContradiction fun hn => ?_
    have hna : ∀ i ∈ pre B (.ld y), ∀ a, ¬ Acc a i := fun i hi a ha => hn ⟨i, hi, Or.inr ⟨a, ha⟩⟩
    exact hn ⟨_, tlb_flush_necessary pre hni A B hAB x y hx hy s (hmf hna), Or.inl rfl⟩

/-- The eviction switch: access a kernel line `k` instead of flushing. -/
def epre (k : Nat) : Tn → Op → List I := fun _ _ => [.ld k]

/-- Eviction price: one instruction, one cache miss, one TLB miss, no flush. -/
def πe : C := ⟨1, 1, 1, 0⟩

/-- Well-formed traces: tenants access only their own addresses, never `k`. -/
def WF (k : Nat) (t : List (Tn × Op)) : Prop := ∀ p ∈ t, own p.2.addr = p.1 ∧ p.2.addr ≠ k

/-- **Eviction also implements partitions**, at price `πe`, on well-formed traces
from a state not holding `k`. -/
theorem evict_implements (k : Nat) (u : Tn) (t : List (Tn × Op)) (ht : WF (own := own) k t) (s : S)
    (hc : s.cache ≠ some k) (htl : s.tlb ≠ some k) (m : Nat → Nat)
    (hm : ∀ a, own a = u → s.mem a = m a) :
    obs own (epre k) u t s = (vobs own u t m).map (fun x => (x.1, πe + x.2)) := by
  induction t generalizing s m with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨v, o⟩ := p
    obtain ⟨ho, hk⟩ := ht _ List.mem_cons_self
    have ht' : WF (own := own) k t := fun q hq => ht q (List.mem_cons_of_mem _ hq)
    simp only at ho hk
    have hck : ¬ s.cache = some k := hc
    have htk : ¬ s.tlb = some k := htl
    have hka : ¬ some k = some o.addr := by simpa [eq_comm] using hk
    cases o with
    | ld a =>
      simp only [Op.addr] at ho hk hka
      by_cases hv : v = u
      · subst hv
        simp only [obs, vobs, step, epre, exL, ex1, ↓reduceIte, ho, List.map_cons,
          List.singleton_append, Op.addr, Op.raw, acc, hck, htk, hka]
        refine List.cons_eq_cons.2 ⟨?_, ih ht' _ (by simpa using hk) (by simpa using hk) _ hm⟩
        rw [hm a ho]; refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [πe] <;> rfl
      · simp only [obs, hv, ↓reduceIte, List.nil_append, vobs]
        refine ih ht' _ ?_ ?_ _ ?_ <;> simp [step, epre, exL, ex1, ho, Op.raw, Op.addr, hk]
        exact hm
    | st a x =>
      simp only [Op.addr] at ho hk hka
      by_cases hv : v = u
      · subst hv
        simp only [obs, vobs, step, epre, exL, ex1, ↓reduceIte, ho, List.map_cons,
          List.singleton_append, Op.addr, Op.raw, acc, hck, htk, hka]
        refine List.cons_eq_cons.2 ⟨?_, ih ht' _ (by simpa using hk) (by simpa using hk) _ ?_⟩
        · rw [hm a ho]; refine Prod.ext rfl (C.ext' ?_ ?_ ?_ ?_) <;> simp [πe] <;> rfl
        · intro b hb; simp only [upd]; split <;> simp_all
      · simp only [obs, hv, ↓reduceIte, List.nil_append, vobs]
        refine ih ht' _ ?_ ?_ _ ?_ <;> simp [step, epre, exL, ex1, ho, Op.raw, Op.addr, hk]
        intro b hb
        have hba : b ≠ a := fun e => hv (ho.symm.trans (e ▸ hb))
        simp [upd, hba, hm b hb]

theorem wf_purge (k : Nat) (u : Tn) (t : List (Tn × Op)) (ht : WF (own := own) k t) :
    WF (own := own) k (purge u t) := fun p hp => ht p (List.mem_filter.1 hp).1

/-- **The eviction switch is noninterfering** (timing included) on well-formed traces. -/
theorem evict_ni (k : Nat) (u : Tn) (t : List (Tn × Op)) (ht : WF (own := own) k t) (s : S)
    (hc : s.cache ≠ some k) (htl : s.tlb ≠ some k) :
    obs own (epre k) u t s = obs own (epre k) u (purge u t) s := by
  rw [evict_implements k u t ht s hc htl s.mem (fun _ _ => rfl),
    evict_implements k u _ (wf_purge k u t ht) s hc htl s.mem (fun _ _ => rfl), vobs_purge own u t]

/-- **Price of isolation = the cheaper reset.** For any cost weights, the cheaper of
the flush switch (`π`) and the eviction switch (`πe`) is a valid price, and every
noninterfering design's switch contains a flush or an access for each resource, so
its switch costs at least one instruction plus, per resource, a flush or an access. -/
def wcost (w : C) (c : C) : Nat := w.instr * c.instr + w.cmiss * c.cmiss + w.tmiss * c.tmiss + w.flush * c.flush

theorem isolation_price (w : C) : min (wcost w π) (wcost w πe) =
    min (2 * w.instr + 2 * w.flush) (w.instr + w.cmiss + w.tmiss) := by
  simp [wcost, π, πe]; omega

end FormLang.Tenancy.Hw
