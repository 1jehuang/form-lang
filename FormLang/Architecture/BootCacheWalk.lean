import FormLang.Architecture.BootCacheLive
import FormLang.Architecture.BootCache

/-! Universal data-miss and fill safety for the existing normalized table-word
X86 semantics. This is not a refinement of literal byte-addressed loader memory.
`ByteRealizes`/`InterpretsTables` name that separate representation obligation. -/
namespace FormLang.Architecture.BootCacheWalk
open X86 X86.Ni Sys.KBootPages BootCacheLive

private def base (t : Tenant) (l : Nat) := (Sys.KBootPages.root t + (3-l)) * 4096

/-- The virtual indices already checked above a level. -/
private def Route (va l : Nat) : Prop :=
  (l < 3 → idx va 3 = 0) ∧ (l < 2 → idx va 2 = 0) ∧ (l < 1 → idx va 1 = 1)

private theorem route_root (va : Nat) : Route va 3 := by
  simp [Route]

private theorem route_next {va l : Nat} (hl : 0 < l) (hle : l ≤ 3)
    (h : Route va l) (i : idx va l = if l = 1 then 1 else 0) : Route va (l-1) := by
  have casesL : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases casesL with rfl | rfl | rfl <;> simp_all [Route]

private theorem upper {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (l i : Nat) (hl : 0 < l) (hle : l ≤ 3)
    (hi : i < 512) (hu : uBit (m (base t l + i)) = true) :
    i = (if l = 1 then 1 else 0) ∧ nextBase (m (base t l + i)) = base t (l-1) ∧
    wBit (m (base t l + i)) = true ∧ xdBit (m (base t l + i)) = false ∧
    psBit (m (base t l + i)) = false := by
  have h := tables t (3-l) (by omega) i hi
  rw [checked cert t (3-l) (by omega) i hi] at h
  change Same (m (base t l + i)) (expected t (3-l) i) at h
  have u := same_u h
  rw [hu] at u
  rw [same_nb h, same_w h, same_xd h, same_ps h]
  clear h hu tables cert
  have casesL : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  have which : i = (if l = 1 then 1 else 0) := by
    rcases casesL with rfl | rfl | rfl
    all_goals simp only [Nat.reduceSub] at u
    all_goals cases t <;> dsimp only [expected, Sys.KBootPages.root] at u
    all_goals repeat' split at u
    all_goals simp_all [uBit]
  rw [which]
  rcases casesL with rfl | rfl | rfl
  all_goals cases t <;> decide

private theorem walkL_user (va : Nat) : ∀ l b w u x m L,
    (walkL va l b w u x m).1 = some L → L.u = true → u = true
  | 0, b, w, u, x, m, L, hit, user => by
    rw [walkL] at hit
    split at hit
    · simp only [Option.some.injEq] at hit
      subst L
      simp only [Bool.and_eq_true] at user
      exact user.1
    · contradiction
  | l+1, b, w, u, x, m, L, hit, user => by
    rw [walkL] at hit
    split at hit
    · dsimp only at hit
      split at hit
      · simp only [Option.some.injEq] at hit
        subst L
        simp only [Bool.and_eq_true] at user
        exact user.1
      · have h := walkL_user va l _ _ _ _ _ L hit user
        simp only [Bool.and_eq_true] at h
        exact h.1
    · contradiction

private theorem walkL_head_user (va : Nat) : ∀ l b w u x m L,
    (walkL va l b w u x m).1 = some L → L.u = true →
    uBit (m (b + idx va l)) = true
  | 0, b, w, u, x, m, L, hit, user => by
    rw [walkL] at hit
    split at hit
    · simp only [Option.some.injEq] at hit
      subst L
      simp only [Bool.and_eq_true] at user
      exact user.2
    · contradiction
  | l+1, b, w, u, x, m, L, hit, user => by
    rw [walkL] at hit
    split at hit
    · dsimp only at hit
      split at hit
      · simp only [Option.some.injEq] at hit
        subst L
        simp only [Bool.and_eq_true] at user
        exact user.2
      · have h := walkL_user va l _ _ _ _ _ L hit user
        simp only [Bool.and_eq_true] at h
        exact h.2
    · contradiction

private theorem pre_user (m : Nat → Nat) (va k : Nat) : ∀ l b w u x p,
    pre m va k l b w u x = some p → p.2.2.1 = true → u = true
  | 0, b, w, u, x, p, hit, user => by
    rw [pre] at hit
    split at hit
    · simp only [Option.some.injEq] at hit
      subst p
      exact user
    · contradiction
  | l+1, b, w, u, x, p, hit, user => by
    rw [pre] at hit
    split at hit
    · simp only [Option.some.injEq] at hit
      subst p
      exact user
    · dsimp only at hit
      split at hit
      · have h := pre_user m va k l _ _ _ _ p hit user
        simp only [Bool.and_eq_true] at h
        exact h.1
      · contradiction

private theorem pre_at {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (va k : Nat) : ∀ l p,
    l ≤ 3 → k ≤ l → Route va l →
    pre m va k l (base t l) true true false = some p → p.2.2.1 = true →
    p = (base t k, true, true, false) ∧ Route va k
  | 0, p, hl, hk, route, hit, user => by
    have hk0 : k = 0 := by omega
    subst k
    simpa only [pre, ite_true, Option.some.injEq] using And.intro hit.symm route
  | l+1, p, hl, hk, route, hit, user => by
    rw [pre] at hit
    split at hit
    · next eq =>
      simp only [Option.some.injEq] at hit
      subst p
      subst k
      exact ⟨rfl, route⟩
    · next ne =>
      dsimp only at hit
      split at hit
      · have hu := pre_user m va k l _ _ _ _ p hit user
        simp only [Bool.true_and] at hu
        have h := upper cert tables t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) hu
        have rt := route_next (by omega : 0 < l+1) hl route h.1
        simp only [Nat.add_sub_cancel] at h rt
        simp only [h.2.1, h.2.2.1, h.2.2.2.1, hu, Bool.and_self,
          Bool.false_or] at hit
        exact pre_at cert tables t va k l p (by omega) (by omega) rt hit user
      · cases hit

/-- Exact virtual-slot/frame correspondence for a CPL3-reachable checked leaf. -/
structure LeafImage (t : Tenant) (va : Nat) (L : Leaf) : Prop where
  high3 : idx va 3 = 0
  high2 : idx va 2 = 0
  high1 : idx va 1 = 1
  noGlobal : L.g = false
  key : L.pk = 0
  target :
    (idx va 0 = 0 ∧ L.frame = 0x200000 ∧ L.w = false) ∨
    (idx va 0 = slot t ∧ L.frame = (Sys.KBootPages.root t + 4)*4096 ∧ L.w = true) ∨
    (idx va 0 = 4 ∧ L.frame = (Sys.KBootPages.root t + 5)*4096 ∧ L.w = true)

private theorem leaf_entry {b : ByteArray} (cert : check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (i : Nat) (hi : i < 512)
    (hu : uBit (m (base t 0 + i)) = true) :
    let e := m (base t 0 + i)
    gBit e = false ∧ pkOf e = 0 ∧
    ((i = 0 ∧ nextBase e = 0x200000 ∧ wBit e = false) ∨
    (i = slot t ∧ nextBase e = (Sys.KBootPages.root t + 4)*4096 ∧ wBit e = true) ∨
    (i = 4 ∧ nextBase e = (Sys.KBootPages.root t + 5)*4096 ∧ wBit e = true)) := by
  have h := tables t 3 (by decide) i hi
  rw [checked cert t 3 (by decide) i hi] at h
  change Same (m (base t 0 + i)) (expected t 3 i) at h
  have u := same_u h
  rw [hu] at u
  dsimp only
  rw [same_g h, same_pk h, same_nb h, same_w h]
  clear h hu tables cert
  by_cases h0 : i = 0 <;> by_cases hs : i = slot t <;> by_cases h4 : i = 4
  all_goals cases t <;> simp_all [expected, slot, Sys.KBootPages.root,
    uBit, gBit, pkOf, nextBase, wBit]

private theorem walk_at {b : ByteArray} (cert : check b = true) (t : Tenant) (va : Nat) :
    ∀ l m L, l ≤ 3 → Tables b m → Route va l →
    (walkL va l (base t l) true true false m).1 = some L → L.u = true →
    LeafImage t va L
  | 0, m, L, hl, tables, route, hit, user => by
    have hu := walkL_head_user va 0 _ _ _ _ _ L hit user
    have h := leaf_entry cert tables t (idx va 0) (Nat.mod_lt _ (by decide)) hu
    rw [walkL] at hit
    split at hit
    · simp only [Option.some.injEq] at hit
      subst L
      refine ⟨route.1 (by decide), route.2.1 (by decide), route.2.2 (by decide),
        h.1, h.2.1, ?_⟩
      simpa only [Bool.true_and] using h.2.2
    · cases hit
  | l+1, m, L, hl, tables, route, hit, user => by
    have hu := walkL_head_user va (l+1) _ _ _ _ _ L hit user
    have h := upper cert tables t (l+1) (idx va (l+1)) (by omega) hl
      (Nat.mod_lt _ (by decide)) hu
    have rt := route_next (by omega : 0 < l+1) hl route h.1
    simp only [Nat.add_sub_cancel] at h rt
    rw [walkL] at hit
    split at hit
    · dsimp only at hit
      simp only [h.2.2.2.2, Bool.false_eq_true, and_false, ite_false,
        h.2.1, h.2.2.1, hu, h.2.2.2.1, Bool.true_and, Bool.false_or] at hit
      exact walk_at cert t va l _ L (by omega)
        (tables_preserved tables (sameMem_upd _ _ _ (same_setA _))) rt hit user
    · cases hit

private theorem cached_image {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (va k : Nat) (p : Nat × Bool × Bool × Bool)
    (hk : k ≤ 2) (cache : s.psc (pcid s) k (pkey va k) = some p) (L : Leaf)
    (hit : (walkL va k p.1 p.2.1 p.2.2.1 p.2.2.2 s.mem).1 = some L)
    (user : L.u = true) : LeafImage t va L := by
  have cert := live.certified
  simp only [accept, Bool.and_eq_true] at cert
  have hu := walkL_user va k _ _ _ _ _ L hit user
  have pref := psc va k p hk cache
  rw [live.activeRoot] at pref
  change pre s.mem va k 3 (base t 3) true true false = some p at pref
  obtain ⟨hp, route⟩ := pre_at cert.1 live.tables t va k 3 p (by decide)
    (by omega) (route_root va) pref hu
  subst p
  exact walk_at cert.1 t va k s.mem L (by omega) live.tables route hit user

/-- Every user leaf obtained from any sound PSC start matches the checked image,
including after earlier A/D writes. Supervisor-only huge mappings are excluded
by the actual accumulated U bit, not by an external no-large-pages assumption. -/
theorem walkFrom_image {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (va : Nat) (L : Leaf)
    (hit : (walkFrom s va).1 = some L) (user : L.u = true) : LeafImage t va L := by
  cases h0 : s.psc (pcid s) 0 (pkey va 0) with
  | some p =>
    apply cached_image live psc va 0 p (by decide) h0 L
    · simpa only [walkFrom, start, h0] using hit
    · exact user
  | none =>
    cases h1 : s.psc (pcid s) 1 (pkey va 1) with
    | some p =>
      apply cached_image live psc va 1 p (by decide) h1 L
      · simpa only [walkFrom, start, h0, h1] using hit
      · exact user
    | none =>
      cases h2 : s.psc (pcid s) 2 (pkey va 2) with
      | some p =>
        apply cached_image live psc va 2 p (by decide) h2 L
        · simpa only [walkFrom, start, h0, h1, h2] using hit
        · exact user
      | none =>
        have cert := live.certified
        simp only [accept, Bool.and_eq_true] at cert
        apply walk_at cert.1 t va 3 s.mem L (by decide) live.tables (route_root va)
        · simpa only [walkFrom, start, h0, h1, h2, live.activeRoot, base,
            Nat.sub_self, Nat.add_zero] using hit
        · exact user

theorem LeafImage.walk {b : ByteArray} {t : Tenant} {va : Nat} {L : Leaf}
    (cert : check b = true) (h : LeafImage t va L) (wr : Bool)
    (writable : wr = true → L.w = true) :
    Walk b (Sys.KBootPages.root t) (if wr then .write else .read) va
      (L.frame + va % 4096) := by
  have a := checked cert t 0 (by decide) 0 (by decide)
  have c := checked cert t 1 (by decide) 0 (by decide)
  have d := checked cert t 2 (by decide) 1 (by decide)
  have e := checked cert t 3 (by decide) (idx va 0) (Nat.mod_lt _ (by decide))
  have i3 : index va 39 = 0 := h.high3
  have i2 : index va 30 = 0 := h.high2
  have i1 : index va 21 = 1 := h.high1
  have i0 : index va 12 = idx va 0 := rfl
  rcases h.target with ⟨slot0, frame, write⟩ | ⟨slott, frame, write⟩ | ⟨slot4, frame, write⟩
  all_goals cases t <;> cases wr <;>
    simp_all [Walk, Sys.KBootPages.root, expected, pfn, permit, slot]

private theorem allowed_user {s : MSt} {wr : Bool} {L : Leaf}
    (user : s.cpl = 3) (ok : allowed s wr L.w L.u L.pk = true) :
    L.u = true ∧ (wr = true → L.w = true) := by
  cases hu : L.u <;> cases hw : L.w <;> cases wr <;>
    simp_all [allowed]

/-- Successful CPL3 misses refine the checked image relation, without a caller
supplied walk premise. Includes writes that re-walk a clean cached entry. -/
theorem xmiss_walk {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (user : s.cpl = 3)
    (va : Nat) (wr : Bool) (p : Nat) (success : (xmiss s va wr).1 = some p) :
    Walk b (Sys.KBootPages.root t) (if wr then .write else .read) va p := by
  cases hw : (walkFrom s va).1 with
  | none => simp [xmiss, hw] at success
  | some L =>
    simp only [xmiss, hw] at success
    split at success
    · next ok =>
      have hu := allowed_user user ok
      have image := walkFrom_image live psc va L hw hu.1
      have cert := live.certified
      simp only [accept, Bool.and_eq_true] at cert
      have result := image.walk cert.1 wr hu.2
      have eq : L.frame + va % 4096 = p := Option.some.inj success
      rw [← eq]
      exact result
    · cases success

theorem LeafImage.frame_bounds {t : Tenant} {va : Nat} {L : Leaf}
    (h : LeafImage t va L) : L.frame % 4096 = 0 ∧ L.frame < 2^52 := by
  rcases h.target with ⟨_, frame, _⟩ | ⟨_, frame, _⟩ | ⟨_, frame, _⟩
  all_goals rw [frame]
  all_goals cases t <;> decide

theorem LeafImage.cache_safe {t : Tenant} {va : Nat} {L : Leaf}
    (h : LeafImage t va L) (dirty : Bool) :
    (fr (enc L dirty) = 0x200000 ∧ wBit (enc L dirty) = false) ∨
    fr (enc L dirty) = (Sys.KBootPages.root t + 4)*4096 ∨
    fr (enc L dirty) = (Sys.KBootPages.root t + 5)*4096 := by
  have hf := fr_enc L dirty h.frame_bounds.1 h.frame_bounds.2
  rw [hf]
  rcases h.target with ⟨_, frame, write⟩ | ⟨_, frame, _⟩ | ⟨_, frame, _⟩
  · refine Or.inl ⟨frame, ?_⟩
    cases hd : dirty <;> cases hu : L.u <;> cases hx : L.nx <;>
      simp [enc, frame, write, h.key, hu, hx, wBit]
  · exact Or.inr (Or.inl frame)
  · exact Or.inr (Or.inr frame)

/-- Universal preservation for the real miss fill operation. CPL3 permission
checking ensures every newly filled leaf has U, and checked user leaves are
non-global. Faulting and denied walks keep the old TLB. -/
theorem xmiss_safe {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (safe : BootCache.Safe t s)
    (user : s.cpl = 3) (va : Nat) (wr : Bool) :
    BootCache.Safe t { s with tlb := (xmiss s va wr).2.1 } := by
  cases hw : (walkFrom s va).1 with
  | none => simpa only [xmiss, hw] using safe
  | some L =>
    simp only [xmiss, hw]
    split
    · next ok =>
      have hu := allowed_user user ok
      have image := walkFrom_image live psc va L hw hu.1
      simp only [image.noGlobal, Bool.false_eq_true, ite_false]
      constructor
      · intro v e he
        have pn : GTAG ≠ pcid s := by
          have p := Nat.mod_lt s.cr3 (by decide : 0 < 4096)
          unfold pcid GTAG
          omega
        change (if GTAG = pcid s ∧ v = vpn va then _ else s.tlb GTAG v) = some e at he
        simp only [pn, false_and, ite_false] at he
        exact safe.globals v e he
      · intro v e he eu
        change (if pcid s = pcid s ∧ v = vpn va then _ else s.tlb (pcid s) v) = some e at he
        split at he
        · have eq := Option.some.inj he
          subst e
          exact image.cache_safe _
        · exact safe.localFrame v e he eu
    · exact safe

theorem xlate_safe {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (safe : BootCache.Safe t s)
    (user : s.cpl = 3) (va : Nat) (wr : Bool) :
    BootCache.Safe t (translated s va wr) := by
  unfold translated xlate
  split
  · exact safe
  · split
    · exact safe
    · have h := xmiss_safe live psc safe user va wr
      exact ⟨h.globals, h.localFrame⟩

/-- The original M2 hit/miss theorem with its miss premise discharged from the
live checked image and PSC invariant. No VA/frame conclusion is assumed. -/
theorem xlate_no_cross {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (safe : BootCache.Safe t s)
    (user : s.cpl = 3) {va p : Nat} {wr : Bool} (low : va < KBASE)
    (success : (xlate s va wr).1 = some p) : ¬ privateByte (peer t) p := by
  have cert := live.certified
  simp only [accept, Bool.and_eq_true] at cert
  exact BootCache.xlate_no_cross cert.1 safe user low
    (fun _ hit => xmiss_walk live psc user va wr p hit) success

theorem load_safe {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (psc : PscSound s) (safe : BootCache.Safe t s)
    (user : s.cpl = 3) (rd ra : Nat) : BootCache.Safe t (step (.ld rd ra) s).1 := by
  have h := xlate_safe live psc safe user (s.reg ra) false
  unfold translated at h
  simp only [step]
  generalize xlate s (s.reg ra) false = r at h ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩ <;> exact ⟨h.globals, h.localFrame⟩

/-- A trace invariant, not a proof that arbitrary initial caches are safe. -/
structure Ready (b : ByteArray) (t : Tenant) (s : MSt) : Prop where
  live : Live b t s
  psc : PscSound s
  tlb : BootCache.Safe t s
  user : s.cpl = 3

theorem Ready.initial {b : ByteArray} (cert : accept b = true) (t : Tenant) :
    Ready b t (initial b t) := by
  refine ⟨initial_live cert t, initial_psc b t, ?_, rfl⟩
  constructor <;> intro v e he <;> cases he

theorem Ready.load {b : ByteArray} {t : Tenant} {s : MSt}
    (h : Ready b t s) (rd ra : Nat) : Ready b t (step (.ld rd ra) s).1 := by
  refine ⟨live_load h.live rd ra, pscSound_load h.psc rd ra,
    load_safe h.live h.psc h.tlb h.user rd ra, ?_⟩
  simp only [step]
  generalize xlate s (s.reg ra) false = r
  rcases r with ⟨_ | pa, tlb, cost, mem⟩ <;> exact h.user

theorem Ready.loads {b : ByteArray} {t : Tenant} {s : MSt}
    (h : Ready b t s) (ops : List (Nat × Nat)) : Ready b t (loads ops s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op rest ih => exact ih (h.load op.1 op.2)

/-- A checked job-selected flushing MOV CR3 reestablishes the entire invariant
for the incoming tenant. The two image roots may share PCID zero. -/
theorem Ready.switch {b : ByteArray} {t incoming : Tenant} {s : MSt}
    (h : Ready b t s) (rs : Nat) (selected : s.reg rs = jobCR3 b incoming) :
    Ready b incoming (step (.movCr3 rs) s).1 := by
  have cert := h.live.certified
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at cert
  have job := cert.2 incoming (by cases incoming <;> simp)
  have value : s.reg rs = Sys.KBootPages.root incoming * 4096 := selected.trans job
  have bound : s.reg rs < 2^63 := by rw [value]; cases incoming <;> decide
  have nf : s.reg rs / 2^63 % 2 ≠ 1 := by
    rw [Nat.div_eq_of_lt bound]
    decide
  refine ⟨?_, ?_, BootCache.flush h.tlb.globals incoming rs nf, ?_⟩
  · apply live_of_job h.live.certified
    · exact h.live.tables
    · change s.reg rs % 2^63 = jobCR3 b incoming
      rw [Nat.mod_eq_of_lt bound, selected]
  · apply pscSound_cold
    intro k key
    have clear := movCr3_psc rs s k key
    change (step (.movCr3 rs) s).1.psc (s.reg rs % 2^63 % 4096) k key = none
    simpa only [ite_eq_right nf] using clear
  · exact h.user

/-- Byte-addressed table loading obligation, before interpreting model words.
It is separate from proving that a particular ELF loader executes those writes. -/
def ByteRealizes (b : ByteArray) (raw : Nat → Nat) : Prop :=
  ∀ t l, l < 4 → ∀ i, i < 512 →
    raw ((Sys.KBootPages.root t + l)*4096 + 8*i) =
      entry b (Sys.KBootPages.root t + l) i

/-- A 64-bit byte-addressed read oracle for the second PT_LOAD image bytes.
This names the image map, not execution of a loader. -/
def byteImageMem (b : ByteArray) (a : Nat) : Nat :=
  le b (8192 + (a - 257*4096)) 8

theorem byteImageMem_realizes (b : ByteArray) : ByteRealizes b (byteImageMem b) := by
  intro t l hl i hi
  unfold byteImageMem entry
  apply congrArg (fun off => le b off 8)
  cases t <;> simp only [Sys.KBootPages.root] <;> omega

/-- Explicit representation relation: model table indices denote byte-addressed
64-bit cells at eight times the index. Not an equality of the two memories. -/
def InterpretsTables (raw model : Nat → Nat) : Prop :=
  ∀ t l, l < 4 → ∀ i, i < 512 →
    model ((Sys.KBootPages.root t + l)*4096 + i) =
      raw ((Sys.KBootPages.root t + l)*4096 + 8*i)

/-- A table-cell projection. Only its table-slot interpretation is asserted,
not that it replaces raw memory for instruction/data accesses. -/
def tableWordView (raw : Nat → Nat) (a : Nat) : Nat :=
  raw (a / 4096 * 4096 + 8 * (a % 4096))

theorem tableWordView_interprets (raw : Nat → Nat) :
    InterpretsTables raw (tableWordView raw) := by
  intro t l hl i hi
  have hi' : i < 4096 := by omega
  simp [tableWordView, Nat.add_div, Nat.add_mod, Nat.mod_eq_of_lt hi',
    Nat.div_eq_of_lt hi', Nat.not_le.mpr hi']

theorem interpreted_tables {b : ByteArray} {raw model : Nat → Nat}
    (bytes : ByteRealizes b raw) (view : InterpretsTables raw model) : Tables b model := by
  intro t l hl i hi
  rw [view t l hl i hi, bytes t l hl i hi]
  exact Same.refl _

theorem interpreted_table_view {b : ByteArray} {raw : Nat → Nat}
    (bytes : ByteRealizes b raw) : Tables b (tableWordView raw) :=
  interpreted_tables bytes (tableWordView_interprets raw)

theorem byteImageMem_tables (b : ByteArray) : Tables b (tableWordView (byteImageMem b)) :=
  interpreted_table_view (byteImageMem_realizes b)

end FormLang.Architecture.BootCacheWalk
