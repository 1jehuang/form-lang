import FormLang.X86Ni

/-!
# Page-table entry write and clear on the x86 page-table/TLB model (G5)

Kernel code changes a mapping by storing the entry through the direct map and
invalidating the page:

    mov  r1, KBASE+a      ; a = physical address of the entry
    mov  r2, e            ; new entry (0 = clear)
    mov  [r1], r2
    mov  r3, va
    invlpg [r3]

`pteSet a va e` is that sequence on `X86.Machine`; `pteClear a va` stores 0.
Results about the store take `s.cpl ≠ 3` (kernel code in supervisor mode): the direct
map is supervisor-only, so at CPL 3 the store faults.

* `pteSet_post`, `pteSet_cost`: exact final state and exact cost from every
  supervisor-mode state (one page-table write when `PT ≤ a`, one flush, five instructions).
* `pteSet_tlb`: exactly the current-PCID and global TLB entries of `vpn va`
  are removed; every other entry is kept.
* `pteClear_faults`: if the post-state walk for `va` reaches the cleared slot
  (`pre` hypothesis), every later read or write of `va` faults.
* `pteSet_maps`: if the walk reaches the written slot and the new entry is
  present and permits the access, `va` translates to the new frame.
* `noflush_stale`, `stale_witness`: without `invlpg` a cached translation
  survives the store, so after a clear `va` still translates (to the old frame).

The page walk here is the model's (A-bit setting, PCID-tagged TLB and
paging-structure caches); no concurrent walker, no other CPU's TLB
(shootdown is G8/M4).
-/

namespace FormLang.Sys.X86Pte
open FormLang FormLang.X86 FormLang.X86.Ni

/-- Store entry `e` at physical `a` through the direct map, then `INVLPG va`. -/
def pteSet (a va e : Nat) : Prog Insn MSt :=
  .seq (.op (.mov 1 (KBASE + a))) (.seq (.op (.mov 2 e))
    (.seq (.op (.st 1 2)) (.seq (.op (.mov 3 va)) (.op (.invlpg 3)))))

def pteClear (a va : Nat) : Prog Insn MSt := pteSet a va 0

/-- The same store without the invalidation. -/
def pteSetNoFlush (a e : Nat) : Prog Insn MSt :=
  .seq (.op (.mov 1 (KBASE + a))) (.seq (.op (.mov 2 e)) (.op (.st 1 2)))

/-- Registers after the sequence. -/
def regsAfter (s : MSt) (a va e : Nat) : Nat → Nat :=
  upd (upd (upd s.reg 1 (KBASE + a)) 2 e) 3 va

/-- **Exact final state.** Premise `s.cpl ≠ 3`: supervisor-only direct map. -/
theorem pteSet_post (a va e : Nat) (s : MSt) (hc : s.cpl ≠ 3) :
    post Machine (pteSet a va e) s =
      { s with reg := regsAfter s a va e, mem := upd s.mem a e,
               tlb := invPage (invPage s.tlb (pcid s) (vpn va)) GTAG (vpn va),
               psc := pscInv s.psc (pcid s) } := by
  have hk : KBASE ≤ KBASE + a := Nat.le_add_right _ _
  simp [post, pteSet, exec, seqC, step, upd, xlate, hk, hc, fillPsc, dcAcc, regsAfter, pcid]

/-- **Exact cost** from every supervisor-mode state (`s.cpl ≠ 3`; at CPL 3 the
direct-map store faults). -/
theorem pteSet_cost (a va e : Nat) (s : MSt) (hc : s.cpl ≠ 3) :
    cost Machine (pteSet a va e) s = cv 5 1 0 (if PT ≤ a then 1 else 0) 1 0 0 0 := by
  apply Cost.ext; funext r
  have hk : KBASE ≤ KBASE + a := Nat.le_add_right _ _
  cases r <;> simp [cost, pteSet, exec, seqC, step, cv, cd, dcMiss, upd, xlate, hk, hc] <;> split <;> rfl

/-- **TLB effect.** Exactly the entries for `vpn va` under the current PCID and
`GTAG` are dropped. -/
theorem pteSet_tlb (a va e : Nat) (s : MSt) (hc : s.cpl ≠ 3) (q v : Nat) :
    (post Machine (pteSet a va e) s).tlb q v =
      if (q = pcid s ∨ q = GTAG) ∧ v = vpn va then none else s.tlb q v := by
  rw [pteSet_post _ _ _ _ hc]; simp only [invPage]
  by_cases hv : v = vpn va <;> by_cases h1 : q = GTAG <;> by_cases h2 : q = pcid s <;> simp_all

/-- No translation of `va` is cached for the current address space afterwards. -/
theorem pteSet_look (a va e : Nat) (s : MSt) (hc : s.cpl ≠ 3) :
    look (post Machine (pteSet a va e) s).tlb (pcid (post Machine (pteSet a va e) s)) (vpn va) = none := by
  have hp : pcid (post Machine (pteSet a va e) s) = pcid s := by rw [pteSet_post _ _ _ _ hc]; rfl
  simp [look, hp, pteSet_tlb _ _ _ _ hc]

/-! ## The walk along a known path -/

/-- `pre` ignores A/D-only changes to any entry. -/
theorem pre_upd_same (va k : Nat) {mem : Nat → Nat} {c v : Nat} (hs : Same v (mem c)) :
    ∀ l b w u x, pre (upd mem c v) va k l b w u x = pre mem va k l b w u x := by
  intro l
  induction l with
  | zero => intro b w u x; simp [pre]
  | succ l ih =>
    intro b w u x
    have he : Same (upd mem c v (b + idx va (l + 1))) (mem (b + idx va (l + 1))) := by
      unfold upd; split
      · subst_vars; exact hs
      · exact Same.refl _
    simp only [pre]
    rw [same_present he, same_ps he, same_nb he, same_w he, same_u he, same_xd he, ih]

/-- What a level-0 walk step reads from entry `e` at `addr`. -/
def leaf0 (e : Nat) (w u x : Bool) (addr : Nat) : Option Leaf :=
  if present e then some ⟨nextBase e, w && wBit e, u && uBit e, gBit e, addr, x || xdBit e, pkOf e⟩
  else none

theorem leaf0_same {e e' : Nat} (h : Same e e') (w u x : Bool) (addr : Nat) :
    leaf0 e w u x addr = leaf0 e' w u x addr := by
  simp only [leaf0, same_present h, same_nb h, same_w h, same_u h, same_g h, same_xd h, same_pk h]

/-- **Walk along a known path.** If the pure prefix walk reaches the level-0
table at `b0`, the hardware walk's result is decided by the entry at
`b0 + idx va 0` (A-bit updates on the way do not matter). -/
theorem walkL_pre (va : Nat) : ∀ l b w u x mem b0 w0 u0 x0,
    pre mem va 0 l b w u x = some (b0, w0, u0, x0) →
    (walkL va l b w u x mem).1 = leaf0 (mem (b0 + idx va 0)) w0 u0 x0 (b0 + idx va 0) := by
  intro l
  induction l with
  | zero =>
    intro b w u x mem b0 w0 u0 x0 h
    simp only [pre, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [walkL, leaf0]; split <;> rfl
  | succ l ih =>
    intro b w u x mem b0 w0 u0 x0 h
    simp only [pre, Nat.add_one_ne_zero, ite_false] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hp, hps⟩ := hc
      have hps' : ¬ ((l + 1 = 1 ∨ l + 1 = 2) ∧ psBit (mem (b + idx va (l + 1))) = true) := by
        intro ⟨h1, h2⟩; simp [h2] at hps; omega
      have hs : Same (setA (mem (b + idx va (l + 1)))) (mem (b + idx va (l + 1))) := same_setA _
      rw [← pre_upd_same va 0 hs] at h
      rw [walkL]; simp only [hp, ite_true, hps', ite_false]
      rw [ih _ _ _ _ _ _ _ _ _ h]
      apply leaf0_same
      unfold upd; split
      · next heq => rw [heq]; exact hs
      · exact Same.refl _
    · cases h

/-! ## Clear faults, set maps -/

theorem post_pcid (a va e : Nat) (s : MSt) (hc : s.cpl ≠ 3) : pcid (post Machine (pteSet a va e) s) = pcid s := by
  rw [pteSet_post _ _ _ _ hc]; rfl

theorem post_root (a va e : Nat) (s : MSt) (hc : s.cpl ≠ 3) : root (post Machine (pteSet a va e) s) = root s := by
  rw [pteSet_post _ _ _ _ hc]; rfl

/-- After the sequence a translation of `va < KBASE` is a full walk from the
root of the post-state memory. -/
theorem post_xlate (a va e : Nat) (s : MSt) (hc : s.cpl ≠ 3) (hk : va < KBASE) (wr : Bool) :
    let s' := post Machine (pteSet a va e) s
    xlate s' va wr = xmiss s' va wr ∧
      walkFrom s' va = walk (upd s.mem a e) (root s) va := by
  intro s'
  have hl := pteSet_look a va e s hc
  refine ⟨?_, ?_⟩
  · simp only [xlate, Nat.not_le.mpr hk, ite_false, hitOk]
    simp only [s'] at hl ⊢; rw [hl]; rfl
  · have hs : start s' va = (3, root s, true, true, false) := by
      simp only [s', start]; rw [pteSet_post _ _ _ _ hc]; simp [pscInv, root, pcid]
    simp only [walkFrom, hs, walk]; simp only [s']; rw [pteSet_post _ _ _ _ hc]

/-- **Clear faults.** If, in the post-state memory, the walk for `va` reaches
the level-0 table whose slot for `va` is `a`, then after `pteClear a va` every
read and every write of `va` faults. -/
theorem pteClear_faults (a va : Nat) (s : MSt) (hc : s.cpl ≠ 3) (hk : va < KBASE) (wr : Bool)
    {b0 : Nat} {w0 u0 x0 : Bool}
    (hp : pre (upd s.mem a 0) va 0 3 (root s) true true false = some (b0, w0, u0, x0))
    (ha : a = b0 + idx va 0) :
    (xlate (post Machine (pteClear a va) s) va wr).1 = none := by
  obtain ⟨h1, h2⟩ := post_xlate a va 0 s hc hk wr
  simp only [pteClear] at *
  rw [h1]; unfold xmiss; rw [h2]
  have hw := walkL_pre va 3 _ _ _ _ _ _ _ _ _ hp
  simp only [walk] at hw ⊢
  rw [hw, ← ha]; simp [leaf0, upd, present]

/-- **Set maps.** If the walk reaches slot `a`, the new entry `e` is present
and permits the access, then after `pteSet a va e` the access translates to
`e`'s frame. -/
theorem pteSet_maps (a va e : Nat) (s : MSt) (hc : s.cpl ≠ 3) (hk : va < KBASE) (wr : Bool)
    {b0 : Nat} {w0 u0 x0 : Bool}
    (hp : pre (upd s.mem a e) va 0 3 (root s) true true false = some (b0, w0, u0, x0))
    (ha : a = b0 + idx va 0) (he : present e = true)
    (hal : allowed (post Machine (pteSet a va e) s) wr (w0 && wBit e) (u0 && uBit e) (pkOf e) = true) :
    (xlate (post Machine (pteSet a va e) s) va wr).1 = some (nextBase e + va % 4096) := by
  obtain ⟨h1, h2⟩ := post_xlate a va e s hc hk wr
  rw [h1]; unfold xmiss; rw [h2]
  have hw := walkL_pre va 3 _ _ _ _ _ _ _ _ _ hp
  simp only [walk] at hw ⊢
  rw [hw, ← ha]
  simp only [leaf0, upd, ite_true, he]
  simp only [hal, ite_true]

/-! ## Without `invlpg`: stale translations -/

/-- Premise `s.cpl ≠ 3`: supervisor-only direct map. -/
theorem noflush_post (a e : Nat) (s : MSt) (hc : s.cpl ≠ 3) :
    post Machine (pteSetNoFlush a e) s =
      { s with reg := upd (upd s.reg 1 (KBASE + a)) 2 e, mem := upd s.mem a e } := by
  have hk : KBASE ≤ KBASE + a := Nat.le_add_right _ _
  simp [post, pteSetNoFlush, exec, seqC, step, upd, xlate, hk, hc, fillPsc, dcAcc]

/-- **Stale.** Without the invalidation, a usable TLB hit for `va` before the
store gives the same translation afterwards, whatever entry was written
(including 0). -/
theorem noflush_stale (a e va : Nat) (s : MSt) (hc : s.cpl ≠ 3) (wr : Bool) (hh : hitOk s va wr = true) :
    (xlate (post Machine (pteSetNoFlush a e) s) va wr).1 = (xlate s va wr).1 := by
  rw [noflush_post _ _ _ hc]
  unfold xlate
  split
  · rfl
  · have : hitOk { s with reg := upd (upd s.reg 1 (KBASE + a)) 2 e, mem := upd s.mem a e } va wr =
        hitOk s va wr := rfl
    rw [this, hh]; simp only [ite_true]; rfl

/-- Concrete regression: page 5 cached as frame `0x7000` (W, D set); clearing
its entry without `invlpg` leaves the translation live, with `invlpg` (and
the walk reaching the cleared slot) the access faults. -/
def sStale : MSt :=
  { reg := fun _ => 0, mem := fun _ => 0, cr3 := 0,
    tlb := fun q v => if q = 0 ∧ v = 5 then some (0x7000 + 2 + 64) else none,
    btb := fun _ => none, specCtrl := 0 }

theorem stale_witness :
    (xlate (post Machine (pteSetNoFlush 0x9000 0) sStale) (5 * 4096) false).1 = some 0x7000 := by
  rw [noflush_stale _ _ _ _ (by decide) _ (by decide)]; decide

/-- Non-vacuity: a concrete 4-level table (root `0x1000`, PT at `0x4000`)
where page 5's slot is `0x4005`. The `pteClear_faults` hypotheses hold, so
with `invlpg` the cleared page faults, while `stale_witness` shows the
unflushed TLB still translates it. -/
def tbl (a : Nat) : Nat :=
  if a = 0x1000 then 0x2007 else if a = 0x2000 then 0x3007 else
  if a = 0x3000 then 0x4007 else if a = 0x4005 then 0x7067 else 0

def sTbl : MSt := { sStale with mem := tbl, cr3 := 0x1000 }

theorem tbl_pre :
    pre (upd sTbl.mem 0x4005 0) (5 * 4096) 0 3 (root sTbl) true true false =
      some (0x4000, true, true, false) := by decide

theorem cleared_faults (wr : Bool) :
    (xlate (post Machine (pteClear 0x4005 (5 * 4096)) sTbl) (5 * 4096) wr).1 = none :=
  pteClear_faults _ _ _ (by decide) (by decide) wr tbl_pre (by decide)

theorem stale_tbl :
    (xlate (post Machine (pteSetNoFlush 0x4005 0) sTbl) (5 * 4096) false).1 = some 0x7000 := by
  rw [noflush_stale _ _ _ _ (by decide) _ (by decide)]; decide

end FormLang.Sys.X86Pte
