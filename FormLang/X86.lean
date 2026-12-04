import FormLang.Core
import FormLang.Lemmas
import FormLang.Gap

/-!
# An x86-64 subset with an explicit cost model (replaces the RISC-V stand-in `ISA.lean`)

State: general registers, physical memory (word-addressed), `CR3`, a PCID-tagged TLB,
the indirect-branch predictor (BTB) and the `IA32_SPEC_CTRL` MSR.

* **4-level paging with large pages.** `walk` reads PML4, PDPT, PD, PT entries (9 index
  bits each, bits 47..12 of the virtual address), checks the present bit (bit 0) at
  each level, and takes the next table's base from bits 12 and up. `PS` (bit 7) in a
  PDPT/PD entry maps a 1 GiB/2 MiB page and ends the walk. `walk` loads = entries read.
* **Global pages.** `G` (bit 8) in the leaf (CR4.PGE assumed on): the translation is
  cached under tag `GTAG`, matching every PCID. MOV CR3 and INVPCID types 0/1/3 keep it;
  INVLPG and INVPCID type 2 remove it.
* **CR3 / PCID.** `CR3 = base | pcid` with the PCID in bits 11..0. `MOV CR3` with bit 63
  set keeps the TLB; with bit 63 clear it invalidates the entries of the new PCID
  (SDM Vol. 3A 4.10.4.1).
* **TLB.** Indexed by (PCID, virtual page). A miss walks and fills; a faulting walk
  fills nothing. Stores to page tables do *not* update the TLB.
* **INVLPG** invalidates one page in the current PCID. **INVPCID** types 0 (one address
  in a PCID), 1 (one PCID), 2 (all, including global), 3 (all except global).
* **LFENCE** is a speculation barrier (`fence` resource). **WRMSR** with `ECX = 0x49`
  (`IA32_PRED_CMD`) and `EAX` bit 0 is **IBPB**: it clears the BTB. `ECX = 0x48` writes
  `IA32_SPEC_CTRL` (bit 0 IBRS, bit 1 STIBP, bit 2 SSBD).
* **Kernel direct map.** Virtual addresses `≥ KBASE` translate to `va - KBASE` without
  the TLB (an abstraction of the kernel's global large-page direct map).

Drop-in facts for the lower-bound library (as in `ISA.lean`): `noflush_tlb`,
`noptw_pt`, `ptw_le_line`, `flush_le_insn`. Then `snapshot` is re-proved on x86:
exact cost, and per-resource lower bounds over every program.
-/

namespace FormLang.X86

/-- `flush` counts TLB-control instructions (MOV CR3, INVLPG, INVPCID). -/
inductive Res | insn | line | load | ptWrite | flush | walk | fence | ibpb deriving DecidableEq

def cv (insn line load ptw flush walk fence ibpb : Nat) : Cost Res :=
  ⟨fun | .insn => insn | .line => line | .load => load | .ptWrite => ptw | .flush => flush
       | .walk => walk | .fence => fence | .ibpb => ibpb⟩

def PT : Nat := 1 <<< 20
def KBASE : Nat := 1 <<< 47
def PRED_CMD : Nat := 0x49
def SPEC_CTRL : Nat := 0x48

structure MSt where
  reg : Nat → Nat
  mem : Nat → Nat
  cr3 : Nat
  tlb : Nat → Nat → Option Nat
  btb : Nat → Option Nat
  specCtrl : Nat

def upd (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun x => if x = a then v else f x

def pcid (s : MSt) : Nat := s.cr3 % 4096
def root (s : MSt) : Nat := s.cr3 / 4096 * 4096
def vpn (va : Nat) : Nat := va / 4096
def idx (va lvl : Nat) : Nat := va / 2 ^ (12 + 9 * lvl) % 512
def present (e : Nat) : Bool := e % 2 = 1
def nextBase (e : Nat) : Nat := e / 4096 * 4096

def psBit (e : Nat) : Bool := e / 128 % 2 = 1
def gBit (e : Nat) : Bool := e / 256 % 2 = 1

/-- The TLB tag under which global translations are cached (outside the 12-bit PCID
range, so no PCID operation reaches it). -/
def GTAG : Nat := 4096

/-- Walk from level `l` (3 = PML4, 2 = PDPT, 1 = PD, 0 = PT) at table `b`. Returns the
4 KiB frame backing `va` and the global bit of the leaf, and the number of entries
read. A `PS` bit at level 2 (1 GiB page) or level 1 (2 MiB page) ends the walk; the
TLB then caches the 4 KiB piece of the large page that `va` falls in. -/
def walkL (mem : Nat → Nat) (va : Nat) : Nat → Nat → Option (Nat × Bool) × Nat
  | 0, b => let e := mem (b + idx va 0)
      (if present e then some (nextBase e, gBit e) else none, 1)
  | l + 1, b => let e := mem (b + idx va (l + 1))
      if present e then
        if (l + 1 = 1 ∨ l + 1 = 2) ∧ psBit e then
          (some (e / 2 ^ (12 + 9 * (l + 1)) * 2 ^ (12 + 9 * (l + 1)) +
            va % 2 ^ (12 + 9 * (l + 1)) / 4096 * 4096, gBit e), 1)
        else let r := walkL mem va l (nextBase e); (r.1, r.2 + 1)
      else (none, 1)

/-- The 4-level walk from the root. -/
def walk (mem : Nat → Nat) (r va : Nat) : Option (Nat × Bool) × Nat := walkL mem va 3 r

/-- TLB lookup: the current PCID's entry, else a global entry. -/
def look (t : Nat → Nat → Option Nat) (q v : Nat) : Option Nat :=
  match t q v with
  | some f => some f
  | none => t GTAG v

/-- Translate: kernel direct map, else TLB, else walk and fill (global leaves under
`GTAG`). Returns the physical address (if mapped), the new TLB and the walk loads. -/
def xlate (s : MSt) (va : Nat) : Option Nat × (Nat → Nat → Option Nat) × Nat :=
  if KBASE ≤ va then (some (va - KBASE), s.tlb, 0) else
  match look s.tlb (pcid s) (vpn va) with
  | some f => (some (f + va % 4096), s.tlb, 0)
  | none => match walk s.mem (root s) va with
    | (none, w) => (none, s.tlb, w)
    | (some (f, g), w) => (some (f + va % 4096),
        fun q v => if q = (if g then GTAG else pcid s) ∧ v = vpn va then some f else s.tlb q v, w)

def invPage (t : Nat → Nat → Option Nat) (q v : Nat) : Nat → Nat → Option Nat :=
  fun q' v' => if q' = q ∧ v' = v then none else t q' v'
def invPcid (t : Nat → Nat → Option Nat) (q : Nat) : Nat → Nat → Option Nat :=
  fun q' v' => if q' = q then none else t q' v'

inductive Insn
  | mov (rd v : Nat)
  | add (rd a b : Nat)
  | ld (rd ra : Nat)
  | st (ra rs : Nat)
  | movCr3 (rs : Nat)
  | invlpg (ra : Nat)
  | invpcid (ty rq ra : Nat)
  | lfence
  /-- `WRMSR`: MSR index in `RCX` (reg 1), value in `RAX` (reg 0). -/
  | wrmsr

def step : Insn → MSt → MSt × Cost Res
  | .mov rd v, s => ({ s with reg := upd s.reg rd v }, cv 1 0 0 0 0 0 0 0)
  | .add rd a b, s => ({ s with reg := upd s.reg rd (s.reg a + s.reg b) }, cv 1 0 0 0 0 0 0 0)
  | .ld rd ra, s => match xlate s (s.reg ra) with
    | (some pa, t, w) => ({ s with reg := upd s.reg rd (s.mem pa), tlb := t }, cv 1 1 1 0 0 w 0 0)
    | (none, t, w) => ({ s with tlb := t }, cv 1 0 0 0 0 w 0 0)
  | .st ra rs, s => match xlate s (s.reg ra) with
    | (some pa, t, w) => ({ s with mem := upd s.mem pa (s.reg rs), tlb := t },
        cv 1 1 0 (if PT ≤ pa then 1 else 0) 0 w 0 0)
    | (none, t, w) => ({ s with tlb := t }, cv 1 0 0 0 0 w 0 0)
  | .movCr3 rs, s => let v := s.reg rs
      let c := v % 2 ^ 63
      ({ s with cr3 := c, tlb := if v / 2 ^ 63 % 2 = 1 then s.tlb else invPcid s.tlb (c % 4096) },
        cv 1 0 0 0 1 0 0 0)
  | .invlpg ra, s =>
      ({ s with tlb := invPage (invPage s.tlb (pcid s) (vpn (s.reg ra))) GTAG (vpn (s.reg ra)) },
        cv 1 0 0 0 1 0 0 0)
  | .invpcid ty rq ra, s =>
      ({ s with tlb := if ty = 0 then invPage s.tlb (s.reg rq % 4096) (vpn (s.reg ra))
          else if ty = 1 then invPcid s.tlb (s.reg rq % 4096)
          else if ty = 2 then fun _ _ => none
          else fun q v => if q = GTAG then s.tlb q v else none },
        cv 1 0 0 0 1 0 0 0)
  | .lfence, s => (s, cv 1 0 0 0 0 0 1 0)
  | .wrmsr, s =>
      if s.reg 1 = PRED_CMD then
        if s.reg 0 % 2 = 1 then ({ s with btb := fun _ => none }, cv 1 0 0 0 0 0 0 1)
        else (s, cv 1 0 0 0 0 0 0 0)
      else if s.reg 1 = SPEC_CTRL then ({ s with specCtrl := s.reg 0 }, cv 1 0 0 0 0 0 0 0)
      else (s, cv 1 0 0 0 0 0 0 0)

abbrev Machine : Iface Res := ⟨Insn, MSt, step⟩

/-! ## Instruction semantics facts -/

/-- `INVLPG` removes the current PCID's entry and the global entry for that page. -/
theorem invlpg_spec (ra : Nat) (s : MSt) (q v : Nat) :
    (step (.invlpg ra) s).1.tlb q v =
      if q = GTAG ∧ v = vpn (s.reg ra) then none else
      if q = pcid s ∧ v = vpn (s.reg ra) then none else s.tlb q v := rfl

/-- `INVPCID` type 1 removes exactly one PCID's entries, keeping global ones. -/
theorem invpcid_single (rq ra : Nat) (s : MSt) (q v : Nat) :
    (step (.invpcid 1 rq ra) s).1.tlb q v = if q = s.reg rq % 4096 then none else s.tlb q v := rfl

theorem invpcid_single_keeps_global (rq ra : Nat) (s : MSt) (v : Nat) :
    (step (.invpcid 1 rq ra) s).1.tlb GTAG v = s.tlb GTAG v := by
  show (if GTAG = s.reg rq % 4096 then none else s.tlb GTAG v) = _
  rw [if_neg]; have := Nat.mod_lt (s.reg rq) (by decide : 4096 > 0); simp [GTAG] at *; omega

/-- `INVPCID` type 2 clears everything, including global entries. -/
theorem invpcid_all (rq ra : Nat) (s : MSt) (q v : Nat) :
    (step (.invpcid 2 rq ra) s).1.tlb q v = none := rfl

/-- `INVPCID` type 3 clears everything except global entries. -/
theorem invpcid_nonglobal (rq ra : Nat) (s : MSt) (q v : Nat) :
    (step (.invpcid 3 rq ra) s).1.tlb q v = if q = GTAG then s.tlb q v else none := rfl

/-- `MOV CR3` never touches global entries. -/
theorem movCr3_keeps_global (rs : Nat) (s : MSt) (v : Nat) :
    (step (.movCr3 rs) s).1.tlb GTAG v = s.tlb GTAG v := by
  simp only [step]; split
  · rfl
  · simp only [invPcid]; rw [if_neg]
    have := Nat.mod_lt (s.reg rs % 2 ^ 63) (by decide : 4096 > 0); simp [GTAG] at *; omega

/-- `MOV CR3` with bit 63 set (no-flush) keeps every TLB entry. -/
theorem movCr3_noflush (rs : Nat) (s : MSt) (h : s.reg rs / 2 ^ 63 % 2 = 1) :
    (step (.movCr3 rs) s).1.tlb = s.tlb := by simp [step, h]

/-- `MOV CR3` without no-flush invalidates the new PCID and keeps the others. -/
theorem movCr3_flush (rs : Nat) (s : MSt) (h : s.reg rs / 2 ^ 63 % 2 = 0) (q v : Nat) :
    (step (.movCr3 rs) s).1.tlb q v =
      if q = pcid (step (.movCr3 rs) s).1 then none else s.tlb q v := by
  simp [step, h, invPcid, pcid]

/-- `IBPB` (`WRMSR IA32_PRED_CMD`, bit 0) empties the BTB. -/
theorem ibpb_clears (s : MSt) (h1 : s.reg 1 = PRED_CMD) (h0 : s.reg 0 % 2 = 1) (k : Nat) :
    (step .wrmsr s).1.btb k = none := by simp [step, h1, h0]

/-- `WRMSR IA32_SPEC_CTRL` sets IBRS/STIBP/SSBD from `EAX`. -/
theorem specctrl_set (s : MSt) (h1 : s.reg 1 = SPEC_CTRL) :
    (step .wrmsr s).1.specCtrl = s.reg 0 := by
  simp [step, h1, PRED_CMD, SPEC_CTRL]

/-- `LFENCE` changes no architectural state and costs exactly one fence. -/
theorem lfence_spec (s : MSt) : step .lfence s = (s, cv 1 0 0 0 0 0 1 0) := rfl

/-- A walk reads between 1 and 4 entries. -/
theorem walkL_len (mem : Nat → Nat) (va : Nat) : ∀ l b, 1 ≤ (walkL mem va l b).2 ∧ (walkL mem va l b).2 ≤ l + 1
  | 0, b => by simp only [walkL]; omega
  | l + 1, b => by
    have ih := walkL_len mem va l
    simp only [walkL]; split
    · split
      · omega
      · have := ih (nextBase (mem (b + idx va (l + 1)))); omega
    · omega

/-- A TLB miss costs between 1 and 4 page-table loads (4 for 4 KiB, 3 for 2 MiB, 2 for
1 GiB pages, fewer on a fault). -/
theorem miss_walks (s : MSt) (va : Nat) (hk : va < KBASE)
    (hm : look s.tlb (pcid s) (vpn va) = none) :
    1 ≤ (xlate s va).2.2 ∧ (xlate s va).2.2 ≤ 4 := by
  have := walkL_len s.mem va 3 (root s)
  simp only [xlate, if_neg (Nat.not_le.mpr hk), hm]
  split <;> rename_i heq <;> (simp only [walk] at heq; rw [heq] at this; simpa using this)

/-- A TLB hit (own PCID or global) does not walk and returns the cached frame (possibly
stale: stores do not update the TLB). -/
theorem hit_nowalk (s : MSt) (va f : Nat) (hk : va < KBASE) (hh : look s.tlb (pcid s) (vpn va) = some f) :
    xlate s va = (some (f + va % 4096), s.tlb, 0) := by
  simp only [xlate, if_neg (Nat.not_le.mpr hk), hh]

/-- Concrete 4 KiB walk: PML4 at `0x1000`, PDPT `0x2000`, PD `0x3000`, PT `0x4000`, all
indexing entry 0, mapping virtual page 0 to frame `0x5000`, not global, 4 loads. -/
theorem walk_example :
    walk (fun a => if a = 0x1000 then 0x2001 else if a = 0x2000 then 0x3001
      else if a = 0x3000 then 0x4001 else if a = 0x4000 then 0x5001 else 0) 0x1000 0x123 =
      (some (0x5000, false), 4) := by decide

/-- Concrete 2 MiB page with `G` set: the PD entry has `PS` (bit 7) and `G` (bit 8);
virtual `0x3456` lands in 4 KiB piece 3 of the large frame at `0x200000`; 3 loads. -/
theorem walk_example_2m :
    walk (fun a => if a = 0x1000 then 0x2001 else if a = 0x2000 then 0x3001
      else if a = 0x3000 then 0x200000 + 0x181 else 0) 0x1000 0x3456 =
      (some (0x203000, true), 3) := by decide

/-- Concrete 1 GiB page: `PS` in the PDPT entry ends the walk after 2 loads. -/
theorem walk_example_1g :
    walk (fun a => if a = 0x1000 then 0x2001 else if a = 0x2000 then 0x40000000 + 0x81 else 0)
      0x1000 0x5000 = (some (0x40005000, false), 2) := by decide

/-- A non-present PML4 entry faults after one load. -/
theorem walk_notpresent (mem : Nat → Nat) (r va : Nat) (h : present (mem (r + idx va 3)) = false) :
    walk mem r va = (none, 1) := by
  simp [walk, walkL, h]

/-! ## Drop-in facts for the lower-bound library -/

theorem xlate_keeps (s : MSt) (va : Nat) (q v : Nat) (h : s.tlb q v ≠ none) :
    (xlate s va).2.1 q v ≠ none := by
  unfold xlate; split
  · exact h
  · split
    · exact h
    · split
      · exact h
      · simp only; repeat' split
        all_goals simp_all

/-- No TLB-control instruction ⇒ CR3 unchanged and no TLB entry disappears (walks only fill). -/
theorem noflush_tlb (o : Insn) (s : MSt) (h : (step o s).2.get .flush = 0) :
    (step o s).1.cr3 = s.cr3 ∧ ∀ q v, s.tlb q v ≠ none → (step o s).1.tlb q v ≠ none := by
  cases o with
  | ld rd ra =>
    simp only [step]; split <;> rename_i heq <;>
      exact ⟨rfl, fun q v hv => by have := xlate_keeps s (s.reg ra) q v hv; rw [heq] at this; exact this⟩
  | st ra rs =>
    simp only [step]; split <;> rename_i heq <;>
      exact ⟨rfl, fun q v hv => by have := xlate_keeps s (s.reg ra) q v hv; rw [heq] at this; exact this⟩
  | wrmsr => simp only [step]; split <;> (try split) <;> exact ⟨rfl, fun _ _ h => h⟩
  | movCr3 | invlpg | invpcid => simp [step, cv] at h
  | _ => exact ⟨rfl, fun _ _ h => h⟩

/-- No page-table write ⇒ the page-table region is unchanged. -/
theorem noptw_pt (o : Insn) (s : MSt) (h : (step o s).2.get .ptWrite = 0) :
    ∀ a, PT ≤ a → (step o s).1.mem a = s.mem a := by
  intro a ha
  cases o with
  | st ra rs =>
    simp only [step] at h ⊢
    split at h <;> rename_i heq <;> simp only [heq] at h ⊢
    · simp only [cv] at h
      split at h
      · cases h
      · simp only [upd]; split
        · subst_vars; omega
        · rfl
  | ld => simp only [step]; split <;> rfl
  | wrmsr => simp only [step]; split <;> (try split) <;> rfl
  | _ => rfl

/-- Every page-table write is a memory access. -/
theorem ptw_le_line (o : Insn) (s : MSt) : (step o s).2.get .ptWrite ≤ (step o s).2.get .line := by
  cases o <;> simp only [step] <;> (try split) <;> (try split) <;> simp only [cv] <;> (try split) <;> omega

/-- Every TLB-control instruction is an instruction. -/
theorem flush_le_insn (o : Insn) (s : MSt) : (step o s).2.get .flush ≤ (step o s).2.get .insn := by
  cases o <;> simp only [step] <;> (try split) <;> (try split) <;> simp [cv]

theorem fp_le_insn (o : Insn) (s : MSt) :
    (step o s).2.get .flush + (step o s).2.get .ptWrite ≤ (step o s).2.get .insn := by
  cases o <;> simp only [step] <;> (try split) <;> (try split) <;> simp only [cv] <;> (try split) <;> omega

/-! ## `snapshot` on x86

The workspace's leaf entry sits at physical `PT + p`, reached through the direct map.
Shipped code:

    mov  r1, KBASE+PT+p
    mov  r2, RO
    mov  [r1], r2
    mov  r3, p<<12
    invlpg [r3]

Spec: the entry is read-only and no TLB entry (current PCID or global) maps page `p`. -/

namespace Snapshot

def RO : Nat := 1

def code (p : Nat) : Prog Insn MSt :=
  .seq (.op (.mov 1 (KBASE + (PT + p)))) (.seq (.op (.mov 2 RO))
    (.seq (.op (.st 1 2)) (.seq (.op (.mov 3 (p * 4096))) (.op (.invlpg 3)))))

def spec (p : Nat) : MSt → MSt → Prop := fun _ s' => s'.mem (PT + p) = RO ∧ look s'.tlb (pcid s') p = none

theorem meets (p : Nat) : Meets Machine (spec p) (code p) := by
  intro s
  have hk : KBASE ≤ KBASE + (PT + p) := Nat.le_add_right _ _
  simp [spec, post, code, exec, seqC, step, upd, xlate, hk, invPage, vpn, pcid, look]

theorem cost_exact (p : Nat) (s : MSt) : cost Machine (code p) s = cv 5 1 0 1 1 0 0 0 := by
  apply Cost.ext; funext r
  have hk : KBASE ≤ KBASE + (PT + p) := Nat.le_add_right _ _
  have : PT ≤ PT + p := Nat.le_add_right _ _
  cases r <;> simp [cost, code, exec, seqC, step, cv, upd, xlate, hk, this]

def Needed (p : Nat) (s : MSt) : Prop := s.mem (PT + p) ≠ RO ∧ look s.tlb (pcid s) p ≠ none

theorem needs_flush (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 1 ≤ (cost Machine Q s).get .flush := by
  apply Nat.pos_of_ne_zero; intro h0
  have hp := zero_preserves step .flush
    (fun a b => b.cr3 = a.cr3 ∧ ∀ q v, a.tlb q v ≠ none → b.tlb q v ≠ none)
    (fun _ => ⟨rfl, fun _ _ h => h⟩)
    (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, fun q v h => h2.2 q v (h1.2 q v h)⟩)
    (fun o s h => noflush_tlb o s h) Q s h0
  obtain ⟨_, hn⟩ := hQ s
  have hpc : pcid (post Machine Q s) = pcid s := by simp only [pcid]; rw [show (post Machine Q s).cr3 = s.cr3 from hp.1]
  rw [hpc] at hn
  apply hs.2
  simp only [look] at hn ⊢
  split at hn
  · simp at hn
  · rename_i h1
    have e1 : s.tlb (pcid s) p = none := by
      cases hc : s.tlb (pcid s) p with
      | none => rfl
      | some _ => exact absurd h1 (hp.2 _ _ (by simp [hc]))
    have e2 : s.tlb GTAG p = none := by
      cases hc : s.tlb GTAG p with
      | none => rfl
      | some _ => exact absurd hn (hp.2 _ _ (by simp [hc]))
    rw [e1, e2]

theorem needs_ptWrite (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 1 ≤ (cost Machine Q s).get .ptWrite := by
  apply Nat.pos_of_ne_zero; intro h0
  have hpt := zero_preserves step .ptWrite (fun a b => ∀ x, PT ≤ x → b.mem x = a.mem x)
    (fun _ _ _ => rfl) (fun _ _ _ h1 h2 x hx => (h2 x hx).trans (h1 x hx))
    (fun o s h => noptw_pt o s h) Q s h0
  have := (hQ s).1
  rw [show (post Machine Q s).mem (PT + p) = s.mem (PT + p) from hpt _ (Nat.le_add_right _ _)] at this
  exact hs.1 this

theorem needs_line (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 1 ≤ (cost Machine Q s).get .line :=
  Nat.le_trans (needs_ptWrite p Q hQ s hs)
    (dominated step (g := fun c => c.get Res.line) (h := fun c => c.get Res.ptWrite)
      (additive_get _) (additive_get _) ptw_le_line Q s)

theorem needs_insn (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 2 ≤ (cost Machine Q s).get .insn := by
  have := dominated step (g := fun c => c.get Res.insn)
    (h := fun c => c.get Res.flush + c.get Res.ptWrite)
    (additive_get _) (additive_add (additive_get _) (additive_get _)) fp_le_insn Q s
  have h1 := needs_flush p Q hQ s hs
  have h2 := needs_ptWrite p Q hQ s hs
  show 2 ≤ (exec step Q s).2.get .insn
  simp only [cost] at h1 h2
  omega

def lb (p : Nat) (s : MSt) : Cost Res :=
  if s.mem (PT + p) ≠ RO ∧ look s.tlb (pcid s) p ≠ none then cv 2 1 0 1 1 0 0 0 else 0

theorem lowerBound (p : Nat) : LowerBound Machine (spec p) (lb p) := by
  intro Q hQ s r
  unfold lb
  split
  · rename_i hs
    cases r
    · exact needs_insn p Q hQ s hs
    · exact needs_line p Q hQ s hs
    · exact Nat.zero_le _
    · exact needs_ptWrite p Q hQ s hs
    · exact needs_flush p Q hQ s hs
    all_goals exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Optimal in every resource except instructions; the gap is 3 instructions
(address and value setup, and the INVLPG operand). -/
theorem optimal_resources (p : Nat) (s : MSt) (hs : Needed p s) (r : Res) (hr : r ≠ .insn) :
    (cost Machine (code p) s).get r = (lb p s).get r := by
  have hs' : s.mem (PT + p) ≠ RO ∧ look s.tlb (pcid s) p ≠ none := hs
  rw [cost_exact]; unfold lb; rw [if_pos hs']; cases r <;> simp_all [cv]

/-! ## The VM layer callers see -/

inductive VMOp | snapshot

def VM (_p : Nat) : Iface Res where
  Op := VMOp
  St := Nat
  step | .snapshot, _ => (RO, cv 5 1 0 1 1 0 0 0)

def vmImpl (p : Nat) : Impl (VM p) Machine where
  abs t := t.mem (PT + p)
  code | .snapshot => code p
  exact o t := by
    cases o
    exact ⟨(meets p t).1, cost_exact p t⟩

/-- Any caller program, compiled to x86, costs exactly its VM-level cost. -/
theorem caller_cost (p : Nat) (P : Prog VMOp Nat) (t : MSt) :
    cost Machine ((vmImpl p).compile P) t = cost (VM p) P (t.mem (PT + p)) :=
  (vmImpl p).cost_compile P t

end Snapshot

end FormLang.X86
