import FormLang.Architecture.BootCacheWalk

/-! Actual user-range stores in the normalized table-word X86 model.
The low-address hypothesis is essential: X86's direct map bypasses CPL checks. -/
namespace FormLang.Architecture.BootCacheData
open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk

/-- A successful user-range write can target only the tenant's private frames.
No virtual-slot correspondence is assumed for old safe TLB hits. -/
theorem write_private {b : ByteArray} {t : Tenant} {s : MSt}
    (h : Ready b t s) {va p : Nat} (low : va < KBASE)
    (success : (xlate s va true).1 = some p) : privateByte t p := by
  simp only [xlate, ite_eq_right (Nat.not_le.mpr low)] at success
  cases useHit : hitOk s va true with
  | false =>
    simp only [useHit, Bool.false_eq_true, ite_false] at success
    have walk := xmiss_walk h.live h.psc h.user va true p success
    have cert := h.live.certified
    simp only [accept, Bool.and_eq_true] at cert
    have target := confinement cert.1 t .write va p walk
    rcases target with shared | own
    · exact False.elim (shared.2.2 rfl)
    · exact own.1
  | true =>
    cases hit : look s.tlb (pcid s) (vpn va) with
    | none => simp [hitOk, hit] at useHit
    | some e =>
      simp only [useHit, ite_true, hit, Option.getD_some] at success
      split at success
      · next ok =>
        have user : uBit e = true := by
          cases hu : uBit e <;> simp_all [allowed, h.user]
        have write : wBit e = true := by
          cases hw : wBit e <;> simp_all [allowed, h.user]
        have loc : s.tlb (pcid s) (vpn va) = some e := by
          unfold look at hit
          cases hl : s.tlb (pcid s) (vpn va) with
          | none =>
            rw [hl] at hit
            have no := h.tlb.globals _ _ hit
            simp [user] at no
          | some x => simpa [hl] using hit
        have frame := h.tlb.localFrame _ _ loc user
        have eq := Option.some.inj success
        rw [← eq]
        have off := Nat.mod_lt va (by decide : 0 < 4096)
        cases t <;> simp [Sys.KBootPages.root, write] at frame ⊢ <;>
          simp [privateByte, Sys.KBootPages.root] <;> omega
      · cases success

/-- The two private data frames are disjoint from every normalized table slot. -/
theorem private_ne_table {t : Tenant} {p : Nat} (hp : privateByte t p)
    (v : Tenant) (l i : Nat) (hl : l < 4) (hi : i < 512) :
    (Sys.KBootPages.root v + l)*4096+i ≠ p := by
  cases t <;> cases v <;> simp [privateByte, Sys.KBootPages.root] at hp ⊢ <;> omega

theorem tables_store {b : ByteArray} {m : Nat → Nat} (tables : Tables b m)
    {t : Tenant} {p : Nat} (hp : privateByte t p) (payload : Nat) :
    Tables b (upd m p payload) := by
  intro v l hl i hi
  simpa only [upd, ite_eq_right (private_ne_table hp v l i hl hi)] using
    tables v l hl i hi

private def tableBase (t : Tenant) (l : Nat) :=
  (Sys.KBootPages.root t + (3-l))*4096

/-- Any continuing checked upper entry points to the next table. This includes
supervisor prefixes, which a PSC can cache even on a later user fault. -/
private theorem upper_next {b : ByteArray} (cert : check b = true)
    {m : Nat → Nat} (tables : Tables b m) (t : Tenant) (l i : Nat)
    (hl : 0 < l) (hle : l ≤ 3) (hi : i < 512)
    (cont : (present (m (tableBase t l+i)) &&
      !((l = 1 ∨ l = 2) && psBit (m (tableBase t l+i)))) = true) :
    nextBase (m (tableBase t l+i)) = tableBase t (l-1) := by
  have h := tables t (3-l) (by omega) i hi
  rw [checked cert t (3-l) (by omega) i hi] at h
  change Same (m (tableBase t l+i)) (expected t (3-l) i) at h
  rw [same_present h, same_ps h] at cont
  rw [same_nb h]
  have levels : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases levels with rfl | rfl | rfl
  all_goals simp only [Nat.reduceSub] at cont ⊢
  all_goals cases t <;> dsimp only [expected, Sys.KBootPages.root] at cont ⊢
  all_goals repeat' split at cont
  all_goals simp_all [present, psBit, nextBase, tableBase, Sys.KBootPages.root]

/-- Prefix walking depends only on checked table words, not private data. -/
theorem pre_tables {b : ByteArray} (cert : check b = true)
    {m n : Nat → Nat} (mt : Tables b m) (nt : Tables b n) (t : Tenant)
    (va k : Nat) : ∀ l w u x, l ≤ 3 →
    pre m va k l (tableBase t l) w u x = pre n va k l (tableBase t l) w u x
  | 0, w, u, x, hl => by simp [pre]
  | l+1, w, u, x, hl => by
    have hm := mt t (3-(l+1)) (by omega) (idx va (l+1)) (Nat.mod_lt _ (by decide))
    have hn := nt t (3-(l+1)) (by omega) (idx va (l+1)) (Nat.mod_lt _ (by decide))
    have same : Same (m (tableBase t (l+1)+idx va (l+1)))
        (n (tableBase t (l+1)+idx va (l+1))) := hm.trans hn.symm
    rw [pre, pre]
    split
    · rfl
    · simp only [same_present same, same_ps same, same_nb same,
        same_w same, same_u same, same_xd same]
      split
      · next cont =>
        have nb := upper_next cert nt t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) cont
        simp only [Nat.add_sub_cancel] at nb
        rw [nb]
        exact pre_tables cert mt nt t va k l _ _ _ (by omega)
      · rfl

/-- Sound PSC entries survive arbitrary data changes when both memories still
realize the checked tables. Global SameMem would incorrectly constrain payloads. -/
theorem pscSound_tables {b : ByteArray} {t : Tenant} {s r : MSt}
    (live : Live b t s) (sound : PscSound s) (tables : Tables b r.mem)
    (cr3 : r.cr3 = s.cr3) (cache : r.psc = s.psc) : PscSound r := by
  intro va k p hk hp
  have cert := live.certified
  simp only [accept, Bool.and_eq_true] at cert
  have eqroot : X86.root r = X86.root s := by simp [X86.root, cr3]
  have eqpcid : pcid r = pcid s := by simp [pcid, cr3]
  rw [cache, eqpcid] at hp
  rw [eqroot, live.activeRoot]
  change pre r.mem va k 3 (tableBase t 3) true true false = some p
  rw [pre_tables cert.1 tables live.tables t va k 3 true true false (by decide)]
  simpa only [tableBase, Nat.sub_self, Nat.add_zero, ← live.activeRoot] using
    sound va k p hk hp

/-- Actual X86.step, including faulting writes and old clean-entry re-walks.
Payloads are unrestricted natural numbers, not A/D-only updates. -/
theorem Ready.store {b : ByteArray} {t : Tenant} {s : MSt}
    (h : Ready b t s) (ra rs : Nat) (low : s.reg ra < KBASE) :
    Ready b t (step (.st ra rs) s).1 := by
  have live := live_translate h.live (s.reg ra) true
  have psc := pscSound_translate_fill h.psc (s.reg ra) true
  have safe := xlate_safe h.live h.psc h.tlb h.user (s.reg ra) true
  have target : ∀ p, (xlate s (s.reg ra) true).1 = some p → privateByte t p :=
    fun p hit => write_private h low hit
  unfold translated at live psc safe
  simp only [step]
  generalize xlate s (s.reg ra) true = r at live psc safe target ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩
  · exact ⟨⟨live.certified, live.tables, live.activeRoot⟩, psc,
      ⟨safe.globals, safe.localFrame⟩, h.user⟩
  · have own := target pa rfl
    have tables := tables_store live.tables own (s.reg rs)
    refine ⟨⟨live.certified, tables, live.activeRoot⟩, ?_,
      ⟨safe.globals, safe.localFrame⟩, h.user⟩
    exact pscSound_tables
      (s := { s with mem := mem, tlb := tlb, psc := fillPsc s (s.reg ra) })
      ⟨live.certified, live.tables, live.activeRoot⟩ psc tables rfl rfl

/-- The explicit payload write never changes the other tenant's private bytes.
Hardware A/D changes are treated separately by the table-word relation. -/
theorem private_store_peer {m : Nat → Nat} {t : Tenant} {p : Nat}
    (own : privateByte t p) (payload : Nat) {a : Nat} (other : privateByte (peer t) a) :
    upd m p payload a = m a := by
  have ne : a ≠ p := by
    cases t <;> simp [privateByte, peer, Sys.KBootPages.root] at own other <;> omega
  simp [upd, ne]

inductive DataOp where
  | load (rd ra : Nat)
  | store (ra rs : Nat)
  deriving DecidableEq, Repr

def DataOp.insn : DataOp → Insn
  | .load rd ra => .ld rd ra
  | .store ra rs => .st ra rs

def DataOp.address : DataOp → Nat
  | .load _ ra | .store ra _ => ra

def mixed : List DataOp → MSt → MSt
  | [], s => s
  | op :: rest, s => mixed rest (step op.insn s).1

/-- Low bounds are checked on each event's evaluated registers, after prior
loads have modified them. An initial-register bound alone would be unsound. -/
def LowTrace : List DataOp → MSt → Prop
  | [], _ => True
  | op :: rest, s => s.reg op.address < KBASE ∧ LowTrace rest (step op.insn s).1

theorem Ready.dataOp {b : ByteArray} {t : Tenant} {s : MSt}
    (h : Ready b t s) (op : DataOp) (low : s.reg op.address < KBASE) :
    Ready b t (step op.insn s).1 := by
  cases op with
  | load rd ra => exact h.load rd ra
  | store ra rs => exact Ready.store h ra rs low

theorem Ready.mixed {b : ByteArray} {t : Tenant} {s : MSt}
    (h : Ready b t s) (ops : List DataOp) (low : LowTrace ops s) :
    Ready b t (mixed ops s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op rest ih => exact ih (Ready.dataOp h op low.1) low.2

/-- Model table-cell domain, not literal byte-addressed cell starts. -/
def TableAddr (a : Nat) : Prop :=
  ∃ v l i, l < 4 ∧ i < 512 ∧ a = (Sys.KBootPages.root v+l)*4096+i

private theorem here_table (t : Tenant) (l va : Nat) (hl : l ≤ 3) :
    TableAddr (tableBase t l + idx va l) :=
  ⟨t, 3-l, idx va l, by omega, Nat.mod_lt _ (by decide), rfl⟩

private theorem table_ne_private {a q : Nat} (table : TableAddr a)
    {v : Tenant} (own : privateByte v q) : q ≠ a := by
  obtain ⟨t, l, i, hl, hi, rfl⟩ := table
  exact Ne.symm (private_ne_table own t l i hl hi)

private theorem walkL_private {b : ByteArray} (cert : check b = true)
    (t v : Tenant) (va q : Nat) (own : privateByte v q) :
    ∀ l m w u x, l ≤ 3 → Tables b m →
      (walkL va l (tableBase t l) w u x m).2.2 q = m q ∧
      ∀ L, (walkL va l (tableBase t l) w u x m).1 = some L → TableAddr L.addr
  | 0, m, w, u, x, hl, tables => by
    have here := here_table t 0 va hl
    have ne := table_ne_private here own
    rw [walkL]
    split
    · refine ⟨by simp [upd, ne], ?_⟩
      intro L hit
      cases Option.some.inj hit
      exact here
    · exact ⟨rfl, by intro L hit; cases hit⟩
  | l+1, m, w, u, x, hl, tables => by
    have here := here_table t (l+1) va hl
    have ne := table_ne_private here own
    rw [walkL]
    split
    · next present =>
      dsimp only
      split
      · refine ⟨by simp [upd, ne], ?_⟩
        intro L hit
        cases Option.some.inj hit
        exact here
      · next noHuge =>
        have cont : (X86.present (m (tableBase t (l+1)+idx va (l+1))) &&
            !((l+1 = 1 ∨ l+1 = 2) && psBit (m (tableBase t (l+1)+idx va (l+1))))) = true := by
          by_cases hh : l+1 = 1 ∨ l+1 = 2 <;>
            cases ps : psBit (m (tableBase t (l+1)+idx va (l+1))) <;>
            simp_all
        have nb := upper_next cert tables t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) cont
        simp only [Nat.add_sub_cancel] at nb
        rw [nb]
        have ht := tables_preserved tables
          (sameMem_upd m (tableBase t (l+1)+idx va (l+1)) _ (same_setA _))
        have ih := walkL_private cert t v va q own l _
          (w && wBit (m (tableBase t (l+1)+idx va (l+1))))
          (u && uBit (m (tableBase t (l+1)+idx va (l+1))))
          (x || xdBit (m (tableBase t (l+1)+idx va (l+1)))) (by omega) ht
        exact ⟨ih.1.trans (by simp [upd, ne]), ih.2⟩
    · exact ⟨rfl, by intro L hit; cases hit⟩

private theorem pre_base {b : ByteArray} (cert : check b = true)
    {m : Nat → Nat} (tables : Tables b m) (t : Tenant) (va k : Nat) :
    ∀ l w u x p, l ≤ 3 → k ≤ l →
      pre m va k l (tableBase t l) w u x = some p → p.1 = tableBase t k
  | 0, w, u, x, p, hl, hk, hit => by
    have zero : k = 0 := by omega
    subst k
    simp only [pre, ite_true, Option.some.injEq] at hit
    exact congrArg Prod.fst hit.symm
  | l+1, w, u, x, p, hl, hk, hit => by
    rw [pre] at hit
    split at hit
    · next eq =>
      cases Option.some.inj hit
      change tableBase t (l+1) = tableBase t k
      rw [show l+1 = k from eq]
    · next ne =>
      dsimp only at hit
      split at hit
      · next cont =>
        have nb := upper_next cert tables t (l+1) (idx va (l+1)) (by omega) hl
          (Nat.mod_lt _ (by decide)) cont
        simp only [Nat.add_sub_cancel] at nb
        rw [nb] at hit
        exact pre_base cert tables t va k l _ _ _ p (by omega) (by omega) hit
      · cases hit

private theorem start_base {b : ByteArray} {t : Tenant} {s : MSt}
    (live : Live b t s) (sound : PscSound s) (va : Nat) :
    (start s va).2.1 = tableBase t (start s va).1 := by
  have cert := live.certified
  simp only [accept, Bool.and_eq_true] at cert
  have cached : ∀ k p, k ≤ 2 → s.psc (pcid s) k (pkey va k) = some p →
      p.1 = tableBase t k := by
    intro k p hk hp
    have pref := sound va k p hk hp
    rw [live.activeRoot] at pref
    exact pre_base cert.1 live.tables t va k 3 true true false p
      (by decide) (by omega) pref
  unfold start
  split
  · next base w u x hit => exact cached 0 (base,w,u,x) (by decide) hit
  · split
    · next base w u x hit => exact cached 1 (base,w,u,x) (by decide) hit
    · split
      · next base w u x hit => exact cached 2 (base,w,u,x) (by decide) hit
      · exact live.activeRoot

/-- A/D writes from any sound cached prefix, including supervisor/faulting
walks, change no private data byte of either tenant. -/
theorem walkFrom_private {b : ByteArray} {t v : Tenant} {s : MSt}
    (live : Live b t s) (sound : PscSound s) (va q : Nat)
    (own : privateByte v q) :
    (walkFrom s va).2.2 q = s.mem q ∧
    ∀ L, (walkFrom s va).1 = some L → TableAddr L.addr := by
  have cert := live.certified
  simp only [accept, Bool.and_eq_true] at cert
  dsimp only [walkFrom]
  rw [start_base live sound va]
  exact walkL_private cert.1 t v va q own _ _ _ _ _ (start_le s va) live.tables

theorem xmiss_private {b : ByteArray} {t v : Tenant} {s : MSt}
    (live : Live b t s) (sound : PscSound s) (va q : Nat) (wr : Bool)
    (own : privateByte v q) : (xmiss s va wr).2.2.2 q = s.mem q := by
  have hw := walkFrom_private live sound va q own
  cases hit : (walkFrom s va).1 with
  | none => simpa only [xmiss, hit] using hw.1
  | some L =>
    have ne := table_ne_private (hw.2 L hit) own
    simp only [xmiss, hit]
    split
    · cases wr <;> simpa only [Bool.false_eq_true, ite_false, ite_true, upd,
        ne] using hw.1
    · exact hw.1

theorem xlate_private {b : ByteArray} {t v : Tenant} {s : MSt}
    (live : Live b t s) (sound : PscSound s) (va q : Nat) (wr : Bool)
    (own : privateByte v q) : (xlate s va wr).2.2.2 q = s.mem q := by
  unfold xlate
  split
  · rfl
  · split
    · rfl
    · exact xmiss_private live sound va q wr own

/-- Exact other-tenant data equality, not merely equality modulo A/D bits. -/
theorem load_peer {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (rd ra q : Nat) (other : privateByte (peer t) q) :
    (step (.ld rd ra) s).1.mem q = s.mem q := by
  have hw := xlate_private h.live h.psc (s.reg ra) q false other
  simp only [step]
  generalize xlate s (s.reg ra) false = r at hw ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩ <;> exact hw

theorem store_peer {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (ra rs q : Nat) (low : s.reg ra < KBASE) (other : privateByte (peer t) q) :
    (step (.st ra rs) s).1.mem q = s.mem q := by
  have hw := xlate_private h.live h.psc (s.reg ra) q true other
  have target : ∀ p, (xlate s (s.reg ra) true).1 = some p → privateByte t p :=
    fun p hit => write_private h low hit
  simp only [step]
  generalize xlate s (s.reg ra) true = r at hw target ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩
  · exact hw
  · exact (private_store_peer (target pa rfl) (s.reg rs) other).trans hw

theorem mixed_peer {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (ops : List DataOp) (low : LowTrace ops s) (q : Nat)
    (other : privateByte (peer t) q) : (mixed ops s).mem q = s.mem q := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    have next := Ready.dataOp h op low.1
    have tail := ih next low.2
    apply tail.trans
    cases op with
    | load rd ra => exact load_peer h rd ra q other
    | store ra rs => exact store_peer h ra rs q low.1 other

/-- The high-address direct map is supervisor-only: at CPL ≠ 3 a store through it
writes physical `p`. -/
theorem high_store_bypass (s : MSt) (rs p : Nat) (hc : s.cpl ≠ 3) :
    let r := { s with reg := upd s.reg 0 (KBASE+p) }
    (step (.st 0 rs) r).1.mem p = r.reg rs := by
  simp [step, xlate, upd, hc]

/-- At CPL 3 a store through the direct map faults and leaves memory unchanged. -/
theorem high_store_user_faults (s : MSt) (rs p : Nat) (hc : s.cpl = 3) :
    let r := { s with reg := upd s.reg 0 (KBASE+p) }
    (step (.st 0 rs) r).1.mem = s.mem := by
  simp [step, xlate, upd, hc]

end FormLang.Architecture.BootCacheData
