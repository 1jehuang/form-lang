import FormLang.Architecture.ServicePilotTlb

/-! Composition of the TLB switch result with frame reuse.

`ServicePilotTlb.no_stale_access` (translation side, `X86.MSt` with the
normalized word-addressed table view of `BootCacheWalk`) and
`ServiceReuse` (RAM side, `XSt`, 64-bit words at 8-aligned keys) are joined
here. The result: after a flushing switch to the incoming tenant and any
number of CPL3 loads, the next successful user load returns either a word of
the shared read-only page, or the value that the pre-switch memory held at a
private address of the *incoming* tenant. Translation-side A bit writes never
touch private frames (proved below from the checked tables, no premise).

Projection. The two models use the same `Nat → Nat` memory type but
different addressing conventions, so the link is an explicit relation
`Projects v s`: every private address of the incoming tenant holds `v a` in
the pre-switch `MSt` memory. Two instances are discharged from `ServiceReuse`:
* word view: `v a = (reuse ..).m.mem (cell a)` gives `expected i q a`;
* byte view: `v a = Scrub.Low.byte (reuse ..) a` gives
  `getB (expected i q a) (a%8) 1`.
The *raw* identity `s.mem = (reuse ..).m.mem` is not covered: `ServiceReuse`
specifies only aligned keys, so unaligned raw keys of the Nat map are
unconstrained by retirement. That projection premise is left to the caller.

Not covered: stores (a store writes the incoming tenant's own data, and the
D-bit write would need the same frame argument for `wr = true`), instruction
fetch, supervisor accesses, microarchitectural channels. -/
namespace FormLang.Architecture.ServicePilotTlbReuse
open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb

/-- Word-addressed base of the level-`l` table of tenant `t` (3 = PML4). -/
def tbase (t : Tenant) (l : Nat) := (Sys.KBootPages.root t + (3-l)) * 4096

/-- Address outside every walked table window of both tenants. -/
def Off (a : Nat) : Prop := ∀ u l, l ≤ 3 → a < tbase u l ∨ tbase u l + 512 ≤ a

def Shared (p : Nat) : Prop := 0x200000 ≤ p ∧ p < 0x201000

theorem off_private {u : Tenant} {a : Nat} (h : privateByte u a) : Off a := by
  intro u' l hl
  cases u <;> cases u' <;> simp [privateByte, tbase, Sys.KBootPages.root] at h ⊢ <;> omega

private theorem next_table {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (l i : Nat) (hl : 0 < l) (hle : l ≤ 3)
    (hi : i < 512) (pres : present (m (tbase t l + i)) = true)
    (deep : ¬ ((l = 1 ∨ l = 2) ∧ psBit (m (tbase t l + i)) = true)) :
    nextBase (m (tbase t l + i)) = tbase t (l-1) := by
  have h := tables t (3-l) (by omega) i hi
  rw [checked cert t (3-l) (by omega) i hi] at h
  change Same (m (tbase t l + i)) (expected t (3-l) i) at h
  rw [same_present h] at pres
  rw [same_ps h] at deep
  rw [same_nb h]
  clear h tables cert
  have casesL : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases casesL with rfl | rfl | rfl <;> cases t <;>
    simp only [Nat.reduceSub, tbase, Sys.KBootPages.root, Nat.reduceAdd] at pres deep ⊢ <;>
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;>
    by_cases h3 : i = 3 <;> by_cases h4 : i = 4 <;> subst_vars <;>
    simp_all (config := {decide := true}) [Sys.KBootPages.expected,
      present]

private theorem pre_base {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (va k : Nat) : ∀ l w u x p,
    l ≤ 3 → k ≤ l → pre m va k l (tbase t l) w u x = some p → p.1 = tbase t k
  | 0, w, u, x, p, _, hk, hit => by
    have : k = 0 := by omega
    subst k
    simp only [pre, ite_true, Option.some.injEq] at hit
    rw [← hit]
  | l+1, w, u, x, p, hl, hk, hit => by
    rw [pre] at hit
    split at hit
    · next eq =>
      simp only [Option.some.injEq] at hit
      subst eq; rw [← hit]
    · dsimp only at hit
      split at hit
      · next c =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at c
        have nb := next_table cert tables t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) c.1 (by
            intro ⟨h1, h2⟩; rcases c.2 with c | c
            · exact c h1
            · rw [h2] at c; cases c)
        rw [nb, Nat.add_sub_cancel] at hit
        exact pre_base cert tables t va k l _ _ _ p (by omega) (by omega) hit
      · cases hit

private theorem walkL_frame {b : ByteArray} (cert : check b = true) (t : Tenant)
    (va a : Nat) (off : Off a) : ∀ l w u x (m : Nat → Nat), l ≤ 3 → Tables b m →
    (walkL va l (tbase t l) w u x m).2.2 a = m a
  | 0, w, u, x, m, _, _ => by
    have ne : a ≠ tbase t 0 + idx va 0 := by
      have := Nat.mod_lt (va / 2 ^ (12 + 9 * 0)) (by decide : 0 < 512)
      rcases off t 0 (by decide) with h | h <;> simp only [idx] <;> omega
    rw [walkL]; split
    · simp [upd, ne]
    · rfl
  | l+1, w, u, x, m, hl, tables => by
    have ne : a ≠ tbase t (l+1) + idx va (l+1) := by
      have := Nat.mod_lt (va / 2 ^ (12 + 9 * (l+1))) (by decide : 0 < 512)
      rcases off t (l+1) hl with h | h <;> simp only [idx] <;> omega
    rw [walkL]; split
    · next pres =>
      dsimp only; split
      · simp [upd, ne]
      · next deep =>
        have nb := next_table cert tables t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) pres (fun ⟨h1, h2⟩ => deep ⟨h1, h2⟩)
        rw [nb, Nat.add_sub_cancel]
        rw [walkL_frame cert t va a off l _ _ _ _ (by omega)
          (tables_preserved tables (sameMem_upd _ _ _ (same_setA _)))]
        simp [upd, ne]
    · rfl

private theorem root_base {b : ByteArray} {t : Tenant} {s : MSt} (live : Live b t s) :
    X86.root s = tbase t 3 := by
  rw [live.activeRoot]; simp [tbase]

theorem walkFrom_frame {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (va a : Nat) (off : Off a) :
    (walkFrom s va).2.2 a = s.mem a := by
  have cert := live.certified
  simp only [accept, Bool.and_eq_true] at cert
  have cached (k : Nat) (hk : k ≤ 2) (p : Nat × Bool × Bool × Bool)
      (h : s.psc (pcid s) k (pkey va k) = some p) :
      (walkL va k p.1 p.2.1 p.2.2.1 p.2.2.2 s.mem).2.2 a = s.mem a := by
    have pr := psc va k p hk h
    rw [root_base live] at pr
    rw [pre_base cert.1 live.tables t va k 3 _ _ _ p (by decide) (by omega) pr]
    exact walkL_frame cert.1 t va a off k _ _ _ _ (by omega) live.tables
  cases h0 : s.psc (pcid s) 0 (pkey va 0) with
  | some p => simpa only [walkFrom, start, h0] using cached 0 (by decide) p h0
  | none =>
    cases h1 : s.psc (pcid s) 1 (pkey va 1) with
    | some p => simpa only [walkFrom, start, h0, h1] using cached 1 (by decide) p h1
    | none =>
      cases h2 : s.psc (pcid s) 2 (pkey va 2) with
      | some p => simpa only [walkFrom, start, h0, h1, h2] using cached 2 (by decide) p h2
      | none =>
        simp only [walkFrom, start, h0, h1, h2, root_base live]
        exact walkL_frame cert.1 t va a off 3 _ _ _ _ (by decide) live.tables

/-- Loads (A bits only) never change memory off the table windows. -/
theorem load_frame {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (rd ra a : Nat) (off : Off a) : (step (.ld rd ra) s).1.mem a = s.mem a := by
  have hx : (xlate s (s.reg ra) false).2.2.2 a = s.mem a := by
    unfold xlate; split
    · rfl
    · split
      · rfl
      · have hw := walkFrom_frame h.live h.psc (s.reg ra) a off
        unfold xmiss
        generalize walkFrom s (s.reg ra) = r at hw ⊢
        rcases r with ⟨_ | L, c, m⟩
        · exact hw
        · dsimp only; split <;> exact hw
  simp only [step]
  generalize xlate s (s.reg ra) false = r at hx ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩ <;> exact hx

theorem loads_frame {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (ops : List (Nat × Nat)) (a : Nat) (off : Off a) : (loads ops s).mem a = s.mem a := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    exact (ih (h.load op.1 op.2)).trans (load_frame h op.1 op.2 a off)

theorem switch_frame {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t)) (ops : List (Nat × Nat))
    (a : Nat) (off : Off a) : (afterSwitch s rs ops).mem a = s.mem a :=
  (loads_frame (h.switch rs selected) ops a off).trans rfl

/-- Positive confinement of a successful CPL3 data translation (hit or walk). -/
theorem lands {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    {va p : Nat} {wr : Bool} (low : va < KBASE) (success : (xlate s va wr).1 = some p) :
    Shared p ∨ privateByte t p := by
  have cert := h.live.certified
  simp only [accept, Bool.and_eq_true] at cert
  simp only [xlate, ite_eq_right (Nat.not_le.mpr low)] at success
  cases useHit : hitOk s va wr with
  | false =>
    simp only [useHit, Bool.false_eq_true, ite_false] at success
    have w := xmiss_walk h.live h.psc h.user va wr p success
    rcases confinement cert.1 t _ va p w with c | c
    · exact .inl ⟨c.1, c.2.1⟩
    · exact .inr c.1
  | true =>
    cases hit : look s.tlb (pcid s) (vpn va) with
    | none => simp [hitOk, hit] at useHit
    | some e =>
      simp [useHit, hit] at success
      rw [← success.2]
      have ok := success.1
      have u : uBit e = true := by
        cases hu : uBit e <;> simp [allowed, h.user, hu] at ok ⊢
      unfold look at hit
      cases ht : s.tlb (pcid s) (vpn va) with
      | none =>
        rw [ht] at hit
        have g := h.tlb.globals _ _ hit
        simp [u] at g
      | some x =>
        simp [ht] at hit
        subst x
        have f := h.tlb.localFrame _ _ ht u
        have off := Nat.mod_lt va (by decide : 0 < 4096)
        unfold Shared
        cases t <;> simp [privateByte, Sys.KBootPages.root] at f ⊢ <;> omega

/-- Projection of reused RAM onto the pre-switch translation-model memory,
restricted to the incoming tenant's private frames. -/
def Projects (v : Nat → Nat) (u : Tenant) (s : MSt) : Prop :=
  ∀ a, privateByte u a → s.mem a = v a

/-- Generic composition: after the switch and any loads, the next successful
user load reads the shared page or `v pa` at a private address of the
incoming tenant. Never a private address of the outgoing tenant. -/
theorem next_load {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t)) (ops : List (Nat × Nat))
    {v : Nat → Nat} (proj : Projects v (peer t) s) (rd ra : Nat) {pa : Nat}
    (low : (afterSwitch s rs ops).reg ra < KBASE)
    (success : (xlate (afterSwitch s rs ops) ((afterSwitch s rs ops).reg ra) false).1 = some pa) :
    ¬ privateByte t pa ∧
    (Shared pa ∧ (step (.ld rd ra) (afterSwitch s rs ops)).1.reg rd =
        (afterSwitch s rs ops).mem pa ∨
     privateByte (peer t) pa ∧ (step (.ld rd ra) (afterSwitch s rs ops)).1.reg rd = v pa) := by
  have r := switch_ready h rs selected ops
  have nostale := no_stale_access h rs selected ops low success
  generalize hr : afterSwitch s rs ops = z at r low success
  refine ⟨nostale, ?_⟩
  have value : (step (.ld rd ra) z).1.reg rd = z.mem pa := by
    have keep : ∀ a, Off a → (xlate z (z.reg ra) false).2.2.2 a = z.mem a := by
      intro a off
      have := load_frame r rd ra a off
      simp only [step] at this
      revert this
      generalize xlate z (z.reg ra) false = q
      rcases q with ⟨_ | _, _, _, _⟩ <;> exact id
    simp only [step]
    revert success
    generalize hq : xlate z (z.reg ra) false = q
    rcases q with ⟨_ | pa', tlb, cost, mem⟩
    · intro c; cases c
    · intro e
      simp only [Option.some.injEq] at e
      subst e
      simp only [upd, ite_true]
      have := lands r low (by rw [hq])
      rcases this with sh | pr
      · -- shared page: read through the walk memory, equal off table windows
        have off : Off pa' := by
          intro u l hl; unfold Shared at sh
          cases u <;> simp [tbase, Sys.KBootPages.root] <;> omega
        have := keep pa' off; rw [hq] at this; exact this
      · have := keep pa' (off_private pr); rw [hq] at this; exact this
  rcases lands r low success with sh | pr
  · exact .inl ⟨sh, value⟩
  · refine .inr ⟨pr, value.trans ?_⟩
    rw [← hr, switch_frame h rs selected ops pa (off_private pr)]
    exact proj pa pr

open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse in
/-- Composed theorem, word projection: if the pre-switch memory holds, at
every private address of the incoming tenant, the 64-bit reused word
containing it, then the next successful user load after the switch reads
the shared page or `expected i q pa`, a function of the new request only. -/
theorem reused_load_word {img : Image} {uart : Receipt.Bytes} {B : Nat}
    {lsr : Nat → Nat} (ok : ServiceCapstone.check img = some uart)
    (exit : Guest.Exit.check img) (p : Pair img B lsr)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool)
    {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (proj : Projects (fun a => (reuse p.d.out i q).m.mem (cell a)) (peer t) s)
    (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t)) (ops : List (Nat × Nat))
    (rd ra : Nat) {pa : Nat}
    (low : (afterSwitch s rs ops).reg ra < KBASE)
    (success : (xlate (afterSwitch s rs ops) ((afterSwitch s rs ops).reg ra) false).1 = some pa) :
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch s rs ops)).1.reg rd = ServiceReuse.expected i q pa)) := by
  obtain ⟨n, c⟩ := next_load h rs selected ops proj rd ra low success
  refine ⟨n, ?_⟩
  rcases c with ⟨sh, _⟩ | ⟨pr, v⟩
  · exact .inl sh
  · exact .inr ⟨pr, v.trans (word ok exit p small i _ _ pr)⟩

open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse in
/-- Byte projection variant, needing only the terminal `Outcome`. -/
theorem reused_load_byte {img : Image} {uart : Receipt.Bytes} {B : Nat}
    {lsr : Nat → Nat} {p : Pair img B lsr} (post : Outcome p uart)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool)
    {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (proj : Projects (Scrub.Low.byte (reuse p.d.out i q)) (peer t) s)
    (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t)) (ops : List (Nat × Nat))
    (rd ra : Nat) {pa : Nat}
    (low : (afterSwitch s rs ops).reg ra < KBASE)
    (success : (xlate (afterSwitch s rs ops) ((afterSwitch s rs ops).reg ra) false).1 = some pa) :
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch s rs ops)).1.reg rd =
        Isa.getB (ServiceReuse.expected i q pa) (pa%8) 1)) := by
  obtain ⟨n, c⟩ := next_load h rs selected ops proj rd ra low success
  refine ⟨n, ?_⟩
  rcases c with ⟨sh, _⟩ | ⟨pr, v⟩
  · exact .inl sh
  · exact .inr ⟨pr, v.trans (byte post small i _ _ pr)⟩

end FormLang.Architecture.ServicePilotTlbReuse
