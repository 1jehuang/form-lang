import FormLang.X86

/-!
# Control registers and MSRs as `Sys` intrinsics on the x86 model (G9)

`Ctl` extends `X86.Machine` with CR0, CR4, an MSR file and a `#GP` flag. Its
operations are the base x86 instructions plus four privileged intrinsics:

    rdcr n rd      MOV rd, CRn      (n ∈ {0, 3, 4})
    wrcr n rs      MOV CRn, rs
    rdmsr          RDMSR            (index in RCX = reg 1, value to RAX = reg 0)
    wrmsr          WRMSR            (index in RCX, value in RAX)

The 64-bit MSR value is held in one register (the EDX:EAX split is not
modelled). Base `movCr3` and `wrmsr` are routed to the intrinsics, so there is
one CR3/MSR semantics.

Specification (Intel SDM Vol. 3A 2.5, 4.10.4.1; Vol. 4 for MSR indices):

* **Ring 0 only.** With `CPL ≠ 0` every intrinsic raises `#GP` (flag `gp`) and
  changes nothing else (`ring3_gp`).
* **CR3, CR4.PCIDE = 1.** Exactly the base model's `MOV CR3`: bit 63 set keeps
  the TLB, clear invalidates the new PCID's entries (globals kept)
  (`wrcr3_pcid`).
* **CR3, CR4.PCIDE = 0.** Bit 63 is reserved (`#GP`). Otherwise the PCID is 0
  and every non-global entry of PCID 0 and the PCID-0 paging-structure caches
  are invalidated: afterwards no non-global translation of any page is cached
  for the current address space (`wrcr3_nopcid_full`), globals survive
  (`wrcr3_nopcid_global`). PWT/PCD (bits 3, 4) are not modelled and dropped.
* **CR4.** PGE (bit 7) change or PCIDE (bit 17) 1→0 invalidates every TLB entry
  including globals and every paging-structure cache. Setting PCIDE with
  `CR3[11:0] ≠ 0` is `#GP`. SMEP (bit 20) and SMAP (bit 21) drive the base
  model's `smep`/`smap` checks.
* **CR0.** Clearing PG (bit 31) or PE (bit 0) is `#GP` (IA-32e mode); other
  bits (e.g. WP) are stored, no flush (the base model has WP on).
* **MSRs.** `IA32_EFER` (`0xC0000080`) bit 11 drives `nxe`; `IA32_SPEC_CTRL`
  and `IA32_PRED_CMD` (IBPB) are the base model's `wrmsr`; reading
  `IA32_PRED_CMD` (write-only) is `#GP`; others are a plain register file.

Cost is the model's resource vector, not hardware cycles: every intrinsic is
one instruction; a TLB-invalidating write also counts one `flush`
(`wrcr3_cost`, `wrcr4_cost`, `wrcr0_cost`, `rdmsr_cost`, `wrmsr_cost`).
Unknown CR numbers, reserved-bit checks beyond the ones above, and
CPUID-gated availability are left open (raise `#GP` / not modelled).
-/

namespace FormLang.Sys.X86Ctl
open FormLang FormLang.X86

def EFER : Nat := 0xC0000080

def bit (x i : Nat) : Bool := x / 2 ^ i % 2 = 1

structure CSt where
  m : X86.MSt
  cr0 : Nat
  cr4 : Nat
  msr : Nat → Nat
  gp : Bool := false

inductive Op
  | x (i : X86.Insn)
  | rdcr (n rd : Nat)
  | wrcr (n rs : Nat)
  | rdmsr
  | wrmsr

def c1 : Cost Res := cv 1 0 0 0 0 0 0 0
def cf : Cost Res := cv 1 0 0 0 1 0 0 0

def fault (s : CSt) : CSt × Cost Res := ({ s with gp := true }, c1)

def setReg (s : CSt) (rd v : Nat) : CSt := { s with m := { s.m with reg := upd s.m.reg rd v } }

/-- Full invalidation (TLB incl. globals, paging-structure caches). -/
def flushAll (m : X86.MSt) : X86.MSt := { m with tlb := fun _ _ => none, psc := fun _ _ _ => none }

def wrCr3 (s : CSt) (v : Nat) : CSt × Cost Res :=
  if bit s.cr4 17 then
    let r := X86.step (.movCr3 0) { s.m with reg := upd s.m.reg 0 v }
    ({ s with m := { r.1 with reg := s.m.reg } }, r.2)
  else if bit v 63 then fault s
  else ({ s with m := { s.m with cr3 := v % 2 ^ 52 / 4096 * 4096,
                                 tlb := invPcid s.m.tlb 0, psc := pscInv s.m.psc 0 } }, cf)

def cr4Flush (old new : Nat) : Bool :=
  bit old 7 != bit new 7 || (bit old 17 && !bit new 17)

def wrCr4 (s : CSt) (v : Nat) : CSt × Cost Res :=
  if bit v 17 && !bit s.cr4 17 && s.m.cr3 % 4096 != 0 then fault s
  else
    let m := { s.m with smep := bit v 20, smap := bit v 21 }
    if cr4Flush s.cr4 v then ({ s with cr4 := v, m := flushAll m }, cf)
    else ({ s with cr4 := v, m := m }, c1)

def wrCr0 (s : CSt) (v : Nat) : CSt × Cost Res :=
  if !bit v 31 || !bit v 0 then fault s else ({ s with cr0 := v }, c1)

def rdMsr (s : CSt) : CSt × Cost Res :=
  let i := s.m.reg 1
  if i = PRED_CMD then fault s
  else if i = SPEC_CTRL then (setReg s 0 s.m.specCtrl, c1)
  else (setReg s 0 (s.msr i), c1)

def wrMsr (s : CSt) : CSt × Cost Res :=
  let i := s.m.reg 1
  let v := s.m.reg 0
  if i = PRED_CMD ∨ i = SPEC_CTRL then
    let r := X86.step .wrmsr s.m
    ({ s with m := r.1 }, r.2)
  else if i = EFER then ({ s with msr := upd s.msr i v, m := { s.m with nxe := bit v 11 } }, c1)
  else ({ s with msr := upd s.msr i v }, c1)

def ring0 (s : CSt) (k : CSt × Cost Res) : CSt × Cost Res := if s.m.cpl = 0 then k else fault s

def step : Op → CSt → CSt × Cost Res
  | .x (.movCr3 rs), s => ring0 s (wrCr3 s (s.m.reg rs))
  | .x .wrmsr, s => ring0 s (wrMsr s)
  | .x i, s => let r := X86.step i s.m; ({ s with m := r.1 }, r.2)
  | .rdcr n rd, s => ring0 s <|
      if n = 0 then (setReg s rd s.cr0, c1)
      else if n = 3 then (setReg s rd s.m.cr3, c1)
      else if n = 4 then (setReg s rd s.cr4, c1)
      else fault s
  | .wrcr n rs, s => ring0 s <|
      if n = 0 then wrCr0 s (s.m.reg rs)
      else if n = 3 then wrCr3 s (s.m.reg rs)
      else if n = 4 then wrCr4 s (s.m.reg rs)
      else fault s
  | .rdmsr, s => ring0 s (rdMsr s)
  | .wrmsr, s => ring0 s (wrMsr s)

abbrev Ctl : Iface Res := ⟨Op, CSt, step⟩

/-- Privileged intrinsics. -/
def Priv : Op → Prop
  | .x (.movCr3 _) | .x .wrmsr | .rdcr _ _ | .wrcr _ _ | .rdmsr | .wrmsr => True
  | _ => False

/-! ## Ring 0 only -/

theorem ring3_gp (o : Op) (s : CSt) (hp : Priv o) (hc : s.m.cpl ≠ 0) :
    step o s = ({ s with gp := true }, c1) := by
  cases o with
  | x i => cases i <;> simp_all [Priv, step, ring0, fault]
  | _ => simp_all [Priv, step, ring0, fault]

/-! ## CR3 -/

theorem wrcr3_pcid (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0) (hp : bit s.cr4 17 = true) :
    (step (.wrcr 3 rs) s).1.m =
      { (X86.step (.movCr3 rs) s.m).1 with reg := s.m.reg } ∧
    (step (.wrcr 3 rs) s).2 = (X86.step (.movCr3 rs) s.m).2 := by
  simp [step, ring0, h0, wrCr3, hp, X86.step, upd]

/-- With PCIDs off, after `MOV CR3` no non-global translation of any page is
cached for the current address space (PCID 0): a lookup returns only a global
entry. -/
theorem wrcr3_nopcid_full (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0)
    (hp : bit s.cr4 17 = false) (h63 : bit (s.m.reg rs) 63 = false) (v : Nat) :
    let s' := (step (.wrcr 3 rs) s).1
    s'.gp = s.gp ∧ pcid s'.m = 0 ∧ s'.m.tlb (pcid s'.m) v = none ∧
      look s'.m.tlb (pcid s'.m) v = s.m.tlb GTAG v ∧
      (∀ k key, s'.m.psc (pcid s'.m) k key = none) := by
  have hpc : s.m.reg rs % 2 ^ 52 / 4096 * 4096 % 4096 = 0 := Nat.mul_mod_left _ _
  simp [step, ring0, h0, wrCr3, hp, h63, pcid, hpc, invPcid, look, pscInv, GTAG]

theorem wrcr3_nopcid_global (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0)
    (hp : bit s.cr4 17 = false) (h63 : bit (s.m.reg rs) 63 = false) (v : Nat) :
    (step (.wrcr 3 rs) s).1.m.tlb GTAG v = s.m.tlb GTAG v := by
  simp [step, ring0, h0, wrCr3, hp, h63, invPcid, GTAG]

theorem wrcr3_nopcid_root (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0)
    (hp : bit s.cr4 17 = false) (h63 : bit (s.m.reg rs) 63 = false) :
    root (step (.wrcr 3 rs) s).1.m = s.m.reg rs % 2 ^ 52 / 4096 * 4096 := by
  simp [step, ring0, h0, wrCr3, hp, h63, root]

theorem wrcr3_nopcid_rsvd (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0)
    (hp : bit s.cr4 17 = false) (h63 : bit (s.m.reg rs) 63 = true) :
    step (.wrcr 3 rs) s = ({ s with gp := true }, c1) := by
  simp [step, ring0, h0, wrCr3, hp, h63, fault]

/-- **Exact cost** of a ring-0 `MOV CR3`: one instruction and one flush,
unless it faults (PCIDE off, bit 63 set). -/
theorem wrcr3_cost (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0) :
    (step (.wrcr 3 rs) s).2 =
      if bit s.cr4 17 = false ∧ bit (s.m.reg rs) 63 = true then c1 else cf := by
  by_cases hp : bit s.cr4 17 <;> by_cases h : bit (s.m.reg rs) 63 <;>
    simp [step, ring0, h0, wrCr3, hp, h, X86.step, fault, cf]

/-- Base `movCr3` is the intrinsic. -/
theorem movCr3_is_wrcr3 (rs : Nat) (s : CSt) : step (.x (.movCr3 rs)) s = step (.wrcr 3 rs) s := by
  simp [step]

/-! ## CR4 -/

theorem wrcr4_flush (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0)
    (hok : ¬ (bit (s.m.reg rs) 17 = true ∧ bit s.cr4 17 = false ∧ s.m.cr3 % 4096 ≠ 0))
    (hf : cr4Flush s.cr4 (s.m.reg rs) = true) (q v : Nat) :
    (step (.wrcr 4 rs) s).1.m.tlb q v = none ∧ (step (.wrcr 4 rs) s).1.cr4 = s.m.reg rs := by
  have : (bit (s.m.reg rs) 17 && !bit s.cr4 17 && s.m.cr3 % 4096 != 0) = false := by
    revert hok; cases bit (s.m.reg rs) 17 <;> cases bit s.cr4 17 <;> simp
  simp [step, ring0, h0, wrCr4, this, hf, flushAll]

/-- Toggling only SMEP/SMAP (no PGE/PCIDE change) keeps the TLB and switches the checks. -/
theorem wrcr4_keep (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0)
    (hok : ¬ (bit (s.m.reg rs) 17 = true ∧ bit s.cr4 17 = false ∧ s.m.cr3 % 4096 ≠ 0))
    (hf : cr4Flush s.cr4 (s.m.reg rs) = false) :
    (step (.wrcr 4 rs) s).1.m = { s.m with smep := bit (s.m.reg rs) 20, smap := bit (s.m.reg rs) 21 } := by
  have : (bit (s.m.reg rs) 17 && !bit s.cr4 17 && s.m.cr3 % 4096 != 0) = false := by
    revert hok; cases bit (s.m.reg rs) 17 <;> cases bit s.cr4 17 <;> simp
  simp [step, ring0, h0, wrCr4, this, hf]

theorem wrcr4_pcide_gp (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0)
    (h1 : bit (s.m.reg rs) 17 = true) (h2 : bit s.cr4 17 = false) (h3 : s.m.cr3 % 4096 ≠ 0) :
    step (.wrcr 4 rs) s = ({ s with gp := true }, c1) := by
  simp [step, ring0, h0, wrCr4, h1, h2, h3, fault]

theorem wrcr4_cost (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0) :
    (step (.wrcr 4 rs) s).2 =
      if (bit (s.m.reg rs) 17 && !bit s.cr4 17 && s.m.cr3 % 4096 != 0) then c1
      else if cr4Flush s.cr4 (s.m.reg rs) then cf else c1 := by
  by_cases hg : (bit (s.m.reg rs) 17 && !bit s.cr4 17 && s.m.cr3 % 4096 != 0) = true <;>
    by_cases hf : cr4Flush s.cr4 (s.m.reg rs) = true <;>
    simp [step, ring0, h0, wrCr4, fault, hg, hf]

/-! ## CR0 -/

theorem wrcr0_cost (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0) : (step (.wrcr 0 rs) s).2 = c1 := by
  simp only [step, ring0, h0, ite_true, wrCr0, fault]; split <;> rfl

theorem wrcr0_pg_gp (rs : Nat) (s : CSt) (h0 : s.m.cpl = 0) (h : bit (s.m.reg rs) 31 = false) :
    (step (.wrcr 0 rs) s).1.gp = true := by
  simp [step, ring0, h0, wrCr0, h, fault]

theorem wrcr0_keeps_m (rs : Nat) (s : CSt) : (step (.wrcr 0 rs) s).1.m = s.m := by
  by_cases h : s.m.cpl = 0 <;> by_cases hb : (!bit (s.m.reg rs) 31 || !bit (s.m.reg rs) 0) = true <;>
    simp [step, ring0, wrCr0, fault, h, hb]

theorem rdcr_wrcr0 (s : CSt) (h0 : s.m.cpl = 0) (rs rd : Nat)
    (h : bit (s.m.reg rs) 31 = true ∧ bit (s.m.reg rs) 0 = true) :
    (step (.rdcr 0 rd) (step (.wrcr 0 rs) s).1).1.m.reg rd = s.m.reg rs := by
  simp [step, ring0, h0, wrCr0, h, setReg, upd]

/-! ## MSRs -/

theorem rdmsr_cost (s : CSt) (h0 : s.m.cpl = 0) : (step .rdmsr s).2 = c1 := by
  simp only [step, ring0, h0, ite_true, rdMsr, fault]; split <;> (try split) <;> rfl

theorem wrmsr_cost (s : CSt) (h0 : s.m.cpl = 0) :
    (step .wrmsr s).2 =
      if s.m.reg 1 = PRED_CMD ∧ s.m.reg 0 % 2 = 1 then cv 1 0 0 0 0 0 0 1 else c1 := by
  by_cases h1 : s.m.reg 1 = PRED_CMD
  · by_cases h2 : s.m.reg 0 % 2 = 1 <;> simp [step, ring0, h0, wrMsr, h1, h2, X86.step, c1]
  · by_cases h3 : s.m.reg 1 = SPEC_CTRL
    · simp [step, ring0, h0, wrMsr, h3, X86.step, c1, SPEC_CTRL, PRED_CMD]
    · simp only [step, ring0, h0, ite_true, wrMsr, h1, h3, or_self, ite_false, false_and]
      split <;> rfl

/-- Write then read of a plain MSR returns the value. -/
theorem msr_roundtrip (s : CSt) (h0 : s.m.cpl = 0)
    (h1 : s.m.reg 1 ≠ PRED_CMD) (h2 : s.m.reg 1 ≠ SPEC_CTRL) :
    (step .rdmsr (step .wrmsr s).1).1.m.reg 0 = s.m.reg 0 := by
  have hn : ¬ (s.m.reg 1 = PRED_CMD ∨ s.m.reg 1 = SPEC_CTRL) := by simp [h1, h2]
  by_cases he : s.m.reg 1 = EFER
  · simp only [step, ring0, h0, ite_true, wrMsr, he, rdMsr, setReg]
    rw [← he]; simp [h1, h2, upd]
  · simp only [step, ring0, h0, ite_true, wrMsr, hn, ite_false, he, rdMsr, setReg]
    simp [h1, h2, upd]

theorem efer_nxe (s : CSt) (h0 : s.m.cpl = 0) (he : s.m.reg 1 = EFER) :
    (step .wrmsr s).1.m.nxe = bit (s.m.reg 0) 11 := by
  simp [step, ring0, h0, wrMsr, he, EFER, PRED_CMD, SPEC_CTRL]

theorem specctrl_roundtrip (s : CSt) (h0 : s.m.cpl = 0) (h : s.m.reg 1 = SPEC_CTRL) :
    (step .rdmsr (step .wrmsr s).1).1.m.reg 0 = s.m.reg 0 := by
  simp [step, ring0, h0, wrMsr, rdMsr, h, X86.step, setReg, upd, PRED_CMD, SPEC_CTRL]

theorem ibpb_clears (s : CSt) (h0 : s.m.cpl = 0) (h1 : s.m.reg 1 = PRED_CMD)
    (h2 : s.m.reg 0 % 2 = 1) (k : Nat) : (step .wrmsr s).1.m.btb k = none := by
  simp [step, ring0, h0, wrMsr, h1, h2, X86.step]

/-! ## Address-space switch: the PCID matters

Concrete regression: page 5 of PCID 0 is cached (non-global). Switching CR3 to a
new root with PCIDs off drops it (the next access walks); with PCIDs on and
bit 63 set (no-flush switch to PCID 1, then back to PCID 0 with no flush) it
is still cached. -/

def sw0 : CSt :=
  { m := { reg := fun r => if r = 1 then 0x5000 else if r = 2 then 2 ^ 63 + 0x6001
                          else if r = 3 then 2 ^ 63 + 0x1000 else 0,
           mem := fun _ => 0, cr3 := 0x1000,
           tlb := fun q v => if q = 0 ∧ v = 5 then some 0x7067 else none,
           btb := fun _ => none, specCtrl := 0 },
    cr0 := 0x80000001, cr4 := 0, msr := fun _ => 0 }

theorem switch_nopcid_flushes :
    look (step (.wrcr 3 1) sw0).1.m.tlb (pcid (step (.wrcr 3 1) sw0).1.m) 5 = none := by
  decide

def sw1 : CSt := { sw0 with cr4 := 2 ^ 17 }

theorem switch_pcid_keeps :
    let s := (step (.wrcr 3 3) (step (.wrcr 3 2) sw1).1).1
    look s.m.tlb (pcid s.m) 5 = some 0x7067 := by
  decide

end FormLang.Sys.X86Ctl
