import FormLang.Architecture.ServicePilotTlbReuse

/-! Discharging the projection premise of `ServicePilotTlbReuse`.

`ServicePilotTlbReuse.reused_load_word/byte` assume `Projects v (peer t) s`:
the pre-switch translation-model memory holds `v a` at every private address
of the incoming tenant. Here the premise is discharged by construction.

Which state. The pilot memory produced by `ServiceReuse.reuse` is an `XSt`
whose `.m : MSt` uses the byte-addressed layout (a page-table entry `i` of
table page `P` lives at the 8-aligned key `P*4096 + 8*i`). `Ready` (via
`BootCacheLive.Tables`) uses the *normalized* word view (entry `i` at key
`P*4096 + i`). The two layouts disagree on every table page, so
`Ready b t (reuse ..).m` is not derivable and is not claimed. What is
constructed instead is `restaged s u v`: an arbitrary `Ready` state `s` of the
outgoing tenant (its TLB, PSC and A bits are whatever the previous tenant left)
with the incoming tenant's private frames overwritten by `v`, which is how the
restaging of `ServiceReuse.stage` acts on those frames. We prove
* `restaged_ready`: `Ready` is preserved (private frames are disjoint from
  every table window, and the PSC prefixes only read table windows);
* `restaged_projects`: `Projects v u (restaged s u v)`, unconditionally;
* `load_word` / `load_byte`: `reused_load_word/byte` without the projection
  premise, with `v` the reused word or byte of `ServiceReuse.reuse`.

Remaining premise (not discharged): that the hardware state of the real
pilot, after the restage, is `restaged s (peer t) v` for some `Ready b t s`,
i.e. a refinement between the byte-addressed `XSt` layout and the normalized
word view of `BootCacheWalk`. No such layout bridge exists in the tree.

Stores (`store_lands`, `store_frame`, `switched_store`): after the flushing
switch and any CPL3 loads, a successful CPL3 store below `KBASE` writes a
private byte of the incoming tenant, never the shared page, never the outgoing
tenant; and every address off the table windows other than that target is
unchanged (the D-bit write lands in a table window). "Controller" memory is
covered to the extent that it is outside the table windows and the incoming
tenant frames; table words themselves may change only in their A/D bits
(`Ready` is not claimed to be preserved by stores). -/
namespace FormLang.Architecture.ServicePilotTlbProject
open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotTlbReuse

/-! ### Table-window structure (local copies of private helpers) -/

private theorem next_table' {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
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

private theorem pre_base' {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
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
        have nb := next_table' cert tables t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) c.1 (by
            intro ⟨h1, h2⟩; rcases c.2 with c | c
            · exact c h1
            · rw [h2] at c; cases c)
        rw [nb, Nat.add_sub_cancel] at hit
        exact pre_base' cert tables t va k l _ _ _ p (by omega) (by omega) hit
      · cases hit

/-- Address inside some table window. -/
def Win (a : Nat) : Prop := ∃ u l i, l ≤ 3 ∧ i < 512 ∧ a = tbase u l + i

theorem win_not_off {a : Nat} (w : Win a) : ¬ Off a := by
  obtain ⟨u, l, i, hl, hi, rfl⟩ := w
  intro off
  rcases off u l hl with h | h <;> omega

theorem win_not_private {a : Nat} (w : Win a) (u : Tenant) : ¬ privateByte u a :=
  fun p => win_not_off w (off_private p)

/-- PSC prefixes only read table windows. -/
private theorem pre_agree {b : ByteArray} (cert : check b = true) {m n : Nat → Nat}
    (tables : Tables b m) (agree : ∀ a, Win a → n a = m a) (t : Tenant) (va k : Nat) :
    ∀ l w u x, l ≤ 3 →
      pre n va k l (tbase t l) w u x = pre m va k l (tbase t l) w u x
  | 0, w, u, x, _ => by simp [pre]
  | l+1, w, u, x, hl => by
    have e : n (tbase t (l+1) + idx va (l+1)) = m (tbase t (l+1) + idx va (l+1)) :=
      agree _ ⟨t, l+1, _, hl, Nat.mod_lt _ (by decide), rfl⟩
    rw [pre, pre]
    split
    · rfl
    · dsimp only
      rw [e]
      split
      · next c =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at c
        have nb := next_table' cert tables t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) c.1 (by
            intro ⟨h1, h2⟩; rcases c.2 with c | c
            · exact c h1
            · rw [h2] at c; cases c)
        rw [nb, Nat.add_sub_cancel]
        exact pre_agree cert tables agree t va k l _ _ _ (by omega)
      · rfl

/-! ### The restaged state and the discharged projection -/

/-- Outgoing state `s` with the private frames of tenant `u` overwritten by `v`. -/
instance (u : Tenant) (a : Nat) : Decidable (privateByte u a) := by
  unfold privateByte; infer_instance

def restaged (s : MSt) (u : Tenant) (v : Nat → Nat) : MSt :=
  { s with mem := fun a => if privateByte u a then v a else s.mem a }

theorem restaged_projects (s : MSt) (u : Tenant) (v : Nat → Nat) :
    Projects v u (restaged s u v) := by
  intro a h
  simp [restaged, h]

theorem restaged_win (s : MSt) (u : Tenant) (v : Nat → Nat) {a : Nat} (w : Win a) :
    (restaged s u v).mem a = s.mem a := by
  simp [restaged, win_not_private w u]

theorem restaged_off_peer (s : MSt) (u : Tenant) (v : Nat → Nat) {a : Nat}
    (h : ¬ privateByte u a) : (restaged s u v).mem a = s.mem a := by
  simp [restaged, h]

theorem tables_win {b : ByteArray} {m n : Nat → Nat} (tables : Tables b m)
    (agree : ∀ a, Win a → n a = m a) : Tables b n := by
  intro t l hl i hi
  have w : Win ((Sys.KBootPages.root t + l) * 4096 + i) :=
    ⟨t, 3 - l, i, by omega, hi, by simp only [tbase]; congr 2; omega⟩
  rw [agree _ w]
  exact tables t l hl i hi

/-- Restaging the incoming tenant's frames preserves the outgoing `Ready`
invariant, including whatever TLB and PSC contents the previous tenant left. -/
theorem restaged_ready {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (u : Tenant) (v : Nat → Nat) : Ready b t (restaged s u v) := by
  have cert := h.live.certified
  simp only [accept, Bool.and_eq_true] at cert
  have agree : ∀ a, Win a → (restaged s u v).mem a = s.mem a :=
    fun _ w => restaged_win s u v w
  refine ⟨⟨h.live.certified, tables_win h.live.tables agree, h.live.activeRoot⟩, ?_,
    ⟨h.tlb.globals, h.tlb.localFrame⟩, h.user⟩
  intro va k p hk hp
  have rt : X86.root (restaged s u v) = tbase t 3 := by
    show X86.root s = _
    rw [h.live.activeRoot]; simp [tbase]
  rw [rt, pre_agree cert.1 h.live.tables agree t va k 3 _ _ _ (by decide)]
  have := h.psc va k p hk hp
  rwa [show X86.root s = tbase t 3 by rw [h.live.activeRoot]; simp [tbase]] at this

open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse in
/-- `reused_load_word` with the projection premise discharged: on the
restaged state, the next successful user load after the switch reads the
shared page or `expected i q pa`. -/
theorem load_word {img : Image} {uart : Receipt.Bytes} {B : Nat}
    {lsr : Nat → Nat} (ok : ServiceCapstone.check img = some uart)
    (exit : Guest.Exit.check img) (p : Pair img B lsr)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool)
    {b : ByteArray} {t : Tenant} {s0 : MSt} (h0 : Ready b t s0)
    (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat} :
    let s := restaged s0 (peer t) (fun a => (reuse p.d.out i q).m.mem (cell a))
    s.reg rs = jobCR3 b (peer t) →
    (afterSwitch s rs ops).reg ra < KBASE →
    (xlate (afterSwitch s rs ops) ((afterSwitch s rs ops).reg ra) false).1 = some pa →
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch s rs ops)).1.reg rd = ServiceReuse.expected i q pa)) :=
  fun selected low success =>
    reused_load_word ok exit p small i (restaged_ready h0 _ _)
      (restaged_projects _ _ _) rs selected ops rd ra low success

open Backend.X64 BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse in
/-- `reused_load_byte` with the projection premise discharged. -/
theorem load_byte {img : Image} {uart : Receipt.Bytes} {B : Nat}
    {lsr : Nat → Nat} {p : Pair img B lsr} (post : Outcome p uart)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool)
    {b : ByteArray} {t : Tenant} {s0 : MSt} (h0 : Ready b t s0)
    (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat} :
    let s := restaged s0 (peer t) (Scrub.Low.byte (reuse p.d.out i q))
    s.reg rs = jobCR3 b (peer t) →
    (afterSwitch s rs ops).reg ra < KBASE →
    (xlate (afterSwitch s rs ops) ((afterSwitch s rs ops).reg ra) false).1 = some pa →
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch s rs ops)).1.reg rd =
        Isa.getB (ServiceReuse.expected i q pa) (pa%8) 1)) :=
  fun selected low success =>
    reused_load_byte post small i (restaged_ready h0 _ _)
      (restaged_projects _ _ _) rs selected ops rd ra low success

/-- The canonical concrete witness: the cold boot state of the outgoing
tenant, restaged. Its `Ready` invariant needs only the image certificate. -/
theorem initial_restaged_ready {b : ByteArray} (cert : accept b = true) (t : Tenant)
    (v : Nat → Nat) : Ready b t (restaged (BootCacheLive.initial b t) (peer t) v) ∧
    Projects v (peer t) (restaged (BootCacheLive.initial b t) (peer t) v) :=
  ⟨restaged_ready (Ready.initial cert t) _ _, restaged_projects _ _ _⟩

/-! ### Stores -/

private theorem walkL_addr {b : ByteArray} (cert : check b = true) (t : Tenant)
    (va : Nat) : ∀ l w u x (m : Nat → Nat) (L : Leaf), l ≤ 3 → Tables b m →
    (walkL va l (tbase t l) w u x m).1 = some L → Win L.addr
  | 0, w, u, x, m, L, _, _, hw => by
    rw [walkL] at hw; split at hw
    · simp only [Option.some.injEq] at hw
      rw [← hw]; exact ⟨t, 0, _, by decide, Nat.mod_lt _ (by decide), rfl⟩
    · cases hw
  | l+1, w, u, x, m, L, hl, tables, hw => by
    rw [walkL] at hw; split at hw
    · next pres =>
      dsimp only at hw; split at hw
      · simp only [Option.some.injEq] at hw
        rw [← hw]; exact ⟨t, l+1, _, hl, Nat.mod_lt _ (by decide), rfl⟩
      · next deep =>
        have nb := next_table' cert tables t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) pres (fun ⟨h1, h2⟩ => deep ⟨h1, h2⟩)
        rw [nb, Nat.add_sub_cancel] at hw
        exact walkL_addr cert t va l _ _ _ _ L (by omega)
          (tables_preserved tables (sameMem_upd _ _ _ (same_setA _))) hw
    · cases hw

/-- Every leaf reached by a walk (from the root or a cached prefix) sits in a
table window. -/
theorem walkFrom_addr {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (va : Nat) (L : Leaf)
    (hw : (walkFrom s va).1 = some L) : Win L.addr := by
  have cert := live.certified
  simp only [accept, Bool.and_eq_true] at cert
  have rt : X86.root s = tbase t 3 := by rw [live.activeRoot]; simp [tbase]
  have cached (k : Nat) (hk : k ≤ 2) (p : Nat × Bool × Bool × Bool)
      (h : s.psc (pcid s) k (pkey va k) = some p)
      (hw : (walkL va k p.1 p.2.1 p.2.2.1 p.2.2.2 s.mem).1 = some L) : Win L.addr := by
    have pr := psc va k p hk h
    rw [rt] at pr
    rw [pre_base' cert.1 live.tables t va k 3 _ _ _ p (by decide) (by omega) pr] at hw
    exact walkL_addr cert.1 t va k _ _ _ _ L (by omega) live.tables hw
  cases h0 : s.psc (pcid s) 0 (pkey va 0) with
  | some p => simp only [walkFrom, start, h0] at hw; exact cached 0 (by decide) p h0 hw
  | none =>
    cases h1 : s.psc (pcid s) 1 (pkey va 1) with
    | some p => simp only [walkFrom, start, h0, h1] at hw; exact cached 1 (by decide) p h1 hw
    | none =>
      cases h2 : s.psc (pcid s) 2 (pkey va 2) with
      | some p =>
        simp only [walkFrom, start, h0, h1, h2] at hw; exact cached 2 (by decide) p h2 hw
      | none =>
        simp only [walkFrom, start, h0, h1, h2, rt] at hw
        exact walkL_addr cert.1 t va 3 _ _ _ _ L (by decide) live.tables hw

/-- A successful CPL3 write translation below `KBASE` (TLB hit or walk) lands
on a private byte of the current tenant: never the read-only shared page. -/
theorem store_lands {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    {va p : Nat} (low : va < KBASE) (success : (xlate s va true).1 = some p) :
    privateByte t p := by
  have cert := h.live.certified
  simp only [accept, Bool.and_eq_true] at cert
  simp only [xlate, ite_eq_right (Nat.not_le.mpr low)] at success
  cases useHit : hitOk s va true with
  | false =>
    simp only [useHit, Bool.false_eq_true, ite_false] at success
    have w := xmiss_walk h.live h.psc h.user va true p success
    rcases confinement cert.1 t _ va p w with c | c
    · exact absurd rfl c.2.2
    · exact c.1
  | true =>
    cases hit : look s.tlb (pcid s) (vpn va) with
    | none => simp [hitOk, hit] at useHit
    | some e =>
      simp [useHit, hit] at success
      rw [← success.2]
      have ok := success.1
      have u : uBit e = true := by
        cases hu : uBit e <;> simp [allowed, h.user, hu] at ok ⊢
      have wb : wBit e = true := by
        cases hw : wBit e <;> simp [allowed, hw] at ok ⊢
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
        rw [wb] at f
        have off := Nat.mod_lt va (by decide : 0 < 4096)
        cases t <;> simp [privateByte, Sys.KBootPages.root] at f ⊢ <;> omega

/-- Memory effect of a CPL3 store below `KBASE`: every address off the table
windows that is not a private byte of the current tenant is unchanged, whether
the store succeeds or faults (A/D bit writes stay in table windows). -/
theorem store_frame {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (ra rs : Nat) (low : s.reg ra < KBASE) (a : Nat) (off : Off a)
    (mine : ¬ privateByte t a) : (step (.st ra rs) s).1.mem a = s.mem a := by
  have hx : (xlate s (s.reg ra) true).2.2.2 a = s.mem a := by
    unfold xlate
    simp only [Nat.not_le.mpr low, ite_false]
    split
    · rfl
    · have hw := walkFrom_frame h.live h.psc (s.reg ra) a off
      unfold xmiss
      cases hL : (walkFrom s (s.reg ra)).1 with
      | none => simpa [hL] using hw
      | some L =>
        have win := walkFrom_addr h.live h.psc (s.reg ra) L hL
        have ne : a ≠ L.addr := fun e => win_not_off (e ▸ win) off
        simp only [hL]
        split <;> simp [upd, ne, hw]
  have land : ∀ pa, (xlate s (s.reg ra) true).1 = some pa → a ≠ pa :=
    fun pa e ea => mine (ea ▸ store_lands h low e)
  simp only [step]
  revert hx land
  generalize xlate s (s.reg ra) true = r
  rcases r with ⟨_ | pa, tlb, cost, mem⟩
  · intro hx _; exact hx
  · intro hx land
    simp only [upd, land pa rfl, ite_false]; exact hx

/-- Store confinement across the switch: after the flushing switch to the
incoming tenant and any CPL3 loads, a CPL3 store below `KBASE` that succeeds
writes a private byte of the incoming tenant (never the outgoing tenant, never
the shared page), and leaves every address off the table windows that is not
an incoming-tenant private byte unchanged, in particular every private byte of
the outgoing tenant. -/
theorem switched_store {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t)) (ops : List (Nat × Nat))
    (ra rv : Nat) (low : (afterSwitch s rs ops).reg ra < KBASE) :
    (∀ pa, (xlate (afterSwitch s rs ops) ((afterSwitch s rs ops).reg ra) true).1 = some pa →
      privateByte (peer t) pa ∧ ¬ privateByte t pa ∧ ¬ Shared pa) ∧
    (∀ a, Off a → ¬ privateByte (peer t) a →
      (step (.st ra rv) (afterSwitch s rs ops)).1.mem a = s.mem a) := by
  have r := switch_ready h rs selected ops
  refine ⟨fun pa e => ?_, fun a off mine => ?_⟩
  · have pr := store_lands r low e
    refine ⟨pr, ?_, ?_⟩
    · intro q; cases t <;> simp [privateByte, peer, Sys.KBootPages.root] at pr q <;> omega
    · intro q; unfold Shared at q
      cases t <;> simp [privateByte, peer, Sys.KBootPages.root] at pr <;> omega
  · rw [store_frame r ra rv low a off mine, switch_frame h rs selected ops a off]

/-- Outgoing-tenant private bytes survive a switched store unchanged. -/
theorem switched_store_keeps_outgoing {b : ByteArray} {t : Tenant} {s : MSt}
    (h : Ready b t s) (rs : Nat) (selected : s.reg rs = jobCR3 b (peer t))
    (ops : List (Nat × Nat)) (ra rv : Nat) (low : (afterSwitch s rs ops).reg ra < KBASE)
    (a : Nat) (old : privateByte t a) :
    (step (.st ra rv) (afterSwitch s rs ops)).1.mem a = s.mem a :=
  (switched_store h rs selected ops ra rv low).2 a (off_private old) (by
    intro q; cases t <;> simp [privateByte, peer, Sys.KBootPages.root] at old q <;> omega)

end FormLang.Architecture.ServicePilotTlbProject
