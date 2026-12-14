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
inductive Res | insn | line | load | ptWrite | flush | walk | fence | ibpb | dmiss deriving DecidableEq

def cv (insn line load ptw flush walk fence ibpb : Nat) : Cost Res :=
  ⟨fun | .insn => insn | .line => line | .load => load | .ptWrite => ptw | .flush => flush
       | .walk => walk | .fence => fence | .ibpb => ibpb | .dmiss => 0⟩

/-- `k` data-cache misses. -/
def cd (k : Nat) : Cost Res := ⟨fun | .dmiss => k | _ => 0⟩

/-- Data cache geometry: 8-word lines, 4096 direct-mapped sets indexed by line number,
so the set's top 3 bits are the physical page color `pa / 4096 % 8`. Physically
indexed and tagged, shared by all PCIDs; page walks do not go through it. -/
def ctag (pa : Nat) : Nat := pa / 8
def cset (pa : Nat) : Nat := pa / 8 % 4096

def dupd (c : Nat → Option Nat) (i : Nat) (x : Option Nat) : Nat → Option Nat :=
  fun j => if j = i then x else c j

/-- Misses of a data access at `pa` (0 or 1). -/
def dmissOf (c : Nat → Option Nat) (pa : Nat) : Nat := if c (cset pa) = some (ctag pa) then 0 else 1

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
  /-- Current privilege level (3 = user). -/
  cpl : Nat := 0
  /-- `EFER.NXE`, `CR4.SMEP`, `CR4.SMAP`, `RFLAGS.AC`, and the `PKRU` register. -/
  nxe : Bool := true
  smep : Bool := true
  smap : Bool := true
  ac : Bool := false
  pkru : Nat := 0
  /-- Paging-structure caches (SDM 4.10.3): `psc pcid k key` caches the base of the
  level-`k` table (0 = PT, 1 = PD, 2 = PDPT) for the region `key = va / 2^(21+9k)`, with
  the permissions accumulated above it. -/
  psc : Nat → Nat → Nat → Option (Nat × Bool × Bool × Bool) := fun _ _ _ => none
  /-- Data cache: `dc set = some tag`. -/
  dc : Nat → Option Nat := fun _ => none

def upd (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun x => if x = a then v else f x

def pcid (s : MSt) : Nat := s.cr3 % 4096
def root (s : MSt) : Nat := s.cr3 / 4096 * 4096
def vpn (va : Nat) : Nat := va / 4096
def idx (va lvl : Nat) : Nat := va / 2 ^ (12 + 9 * lvl) % 512
def present (e : Nat) : Bool := e % 2 = 1
/-- Physical address bits 12..51 of an entry (bits 52..63 hold PK and XD). -/
def nextBase (e : Nat) : Nat := e % 2 ^ 52 / 4096 * 4096
def xdBit (e : Nat) : Bool := e / 2 ^ 63 % 2 = 1
/-- Protection key, bits 59..62 of the leaf. -/
def pkOf (e : Nat) : Nat := e / 2 ^ 59 % 16

def psBit (e : Nat) : Bool := e / 128 % 2 = 1
def gBit (e : Nat) : Bool := e / 256 % 2 = 1

/-- The TLB tag under which global translations are cached (outside the 12-bit PCID
range, so no PCID operation reaches it). -/
def GTAG : Nat := 4096

def wBit (e : Nat) : Bool := e / 2 % 2 = 1
def uBit (e : Nat) : Bool := e / 4 % 2 = 1
def aBit (e : Nat) : Bool := e / 32 % 2 = 1
def dBit (e : Nat) : Bool := e / 64 % 2 = 1
/-- Hardware sets the accessed bit (bit 5). -/
def setA (e : Nat) : Nat := if aBit e then e else e + 32
/-- Hardware sets the dirty bit (bit 6). -/
def setD (e : Nat) : Nat := if dBit e then e else e + 64
/-- An entry carrying a hardware-set A or D bit. -/
def AD (e : Nat) : Prop := e / 32 % 4 ≠ 0

/-- A walk leaf: 4 KiB frame, effective W and U (ANDed over levels), G, and the
address of the leaf entry. -/
structure Leaf where
  frame : Nat
  w : Bool
  u : Bool
  g : Bool
  addr : Nat
  /-- Effective execute-disable (ORed over levels) and the leaf's protection key. -/
  nx : Bool := false
  pk : Nat := 0

/-- Walk from level `l` (3 = PML4, 2 = PDPT, 1 = PD, 0 = PT) at table `b`, with the
permissions accumulated so far. Sets the accessed bit of every present entry it reads.
Returns the leaf (or a fault), the number of entries read, and the new memory. A `PS`
bit at level 2 (1 GiB) or 1 (2 MiB) ends the walk; the TLB then caches the 4 KiB piece
of the large page that `va` falls in. -/
def walkL (va : Nat) : Nat → Nat → Bool → Bool → Bool → (Nat → Nat) → Option Leaf × Nat × (Nat → Nat)
  | l, b, w, u, x, mem =>
    let a := b + idx va l
    let e := mem a
    if present e then
      let m1 := upd mem a (setA e)
      let w' := w && wBit e
      let u' := u && uBit e
      let x' := x || xdBit e
      match l with
      | 0 => (some ⟨nextBase e, w', u', gBit e, a, x', pkOf e⟩, 1, m1)
      | l + 1 =>
        if (l + 1 = 1 ∨ l + 1 = 2) ∧ psBit e then
          (some ⟨e % 2 ^ 52 / 2 ^ (12 + 9 * (l + 1)) * 2 ^ (12 + 9 * (l + 1)) +
            va % 2 ^ (12 + 9 * (l + 1)) / 4096 * 4096, w', u', gBit e, a, x', pkOf e⟩, 1, m1)
        else let r := walkL va l (nextBase e) w' u' x' m1; (r.1, r.2.1 + 1, r.2.2)
    else (none, 1, mem)

/-- The 4-level walk from the root. -/
def walk (mem : Nat → Nat) (r va : Nat) : Option Leaf × Nat × (Nat → Nat) :=
  walkL va 3 r true true false mem

/-- Pure prefix walk from level `l` down to the level-`k` table: its base and the
permissions accumulated above it, if every entry on the way is present and not a
large-page leaf. -/
def pre (mem : Nat → Nat) (va k : Nat) : Nat → Nat → Bool → Bool → Bool →
    Option (Nat × Bool × Bool × Bool)
  | l, b, w, u, x =>
    if l = k then some (b, w, u, x) else
    match l with
    | 0 => none
    | l + 1 =>
      let e := mem (b + idx va (l + 1))
      if present e && !((l + 1 = 1 ∨ l + 1 = 2) && psBit e) then
        pre mem va k l (nextBase e) (w && wBit e) (u && uBit e) (x || xdBit e)
      else none

def pkey (va k : Nat) : Nat := va / 2 ^ (21 + 9 * k)

/-- Where a walk starts: the deepest paging-structure-cache hit for the current PCID,
else the root. -/
def start (s : MSt) (va : Nat) : Nat × Nat × Bool × Bool × Bool :=
  match s.psc (pcid s) 0 (pkey va 0) with
  | some (b, w, u, x) => (0, b, w, u, x)
  | none => match s.psc (pcid s) 1 (pkey va 1) with
    | some (b, w, u, x) => (1, b, w, u, x)
    | none => match s.psc (pcid s) 2 (pkey va 2) with
      | some (b, w, u, x) => (2, b, w, u, x)
      | none => (3, root s, true, true, false)

theorem start_le (s : MSt) (va : Nat) : (start s va).1 ≤ 3 := by
  unfold start; repeat' split
  all_goals simp

/-- The walk the hardware performs: from the paging-structure-cache start point. -/
def walkFrom (s : MSt) (va : Nat) : Option Leaf × Nat × (Nat → Nat) :=
  let st := start s va
  walkL va st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 s.mem

/-- Fill the paging-structure caches for `va` from the current tables (the SDM permits
caching any present, non-leaf prefix; the fill reads the tables from the root). -/
def fillPsc (s : MSt) (va : Nat) : Nat → Nat → Nat → Option (Nat × Bool × Bool × Bool) :=
  if KBASE ≤ va then s.psc else
  fun q k key => if q = pcid s ∧ k ≤ 2 ∧ key = pkey va k then
    match pre s.mem va k 3 (root s) true true false with
    | some p => some p
    | none => s.psc q k key
  else s.psc q k key

def pscInv (c : Nat → Nat → Nat → Option (Nat × Bool × Bool × Bool)) (q : Nat) :
    Nat → Nat → Nat → Option (Nat × Bool × Bool × Bool) :=
  fun q' k key => if q' = q then none else c q' k key

/-- TLB entries cache `frame + 2·W + 4·U + 64·D + 2^59·PK + 2^63·XD`, the PTE layout. -/
def enc (L : Leaf) (d : Bool) : Nat :=
  L.frame % 2 ^ 52 + (if L.w then 2 else 0) + (if L.u then 4 else 0) + (if d then 64 else 0) +
    L.pk % 16 * 2 ^ 59 + (if L.nx then 2 ^ 63 else 0)
def fr (v : Nat) : Nat := nextBase v

/-- TLB lookup: the current PCID's entry, else a global entry. -/
def look (t : Nat → Nat → Option Nat) (q v : Nat) : Option Nat :=
  match t q v with
  | some f => some f
  | none => t GTAG v

/-- Data access allowed by cached or walked permissions (SDM 4.6): writes need W
(CR0.WP on, so also in supervisor mode); user mode needs U; supervisor access to a user
page faults under SMAP unless RFLAGS.AC; on user pages the protection key's PKRU
access-disable bit blocks all data access and write-disable blocks writes. -/
def allowed (s : MSt) (wr w u : Bool) (pk : Nat) : Bool :=
  let user := decide (s.cpl = 3)
  (!wr || w) && (!user || u) && !(s.smap && !user && u && !s.ac) &&
    (!u || (s.pkru / 2 ^ (2 * pk) % 2 == 0 && (!wr || s.pkru / 2 ^ (2 * pk + 1) % 2 == 0)))

/-- Instruction fetch allowed: XD (with EFER.NXE) forbids it, user mode needs U, and
SMEP forbids supervisor fetch from user pages. Protection keys do not apply to fetches. -/
def fetchAllowed (s : MSt) (u nx : Bool) : Bool :=
  let user := decide (s.cpl = 3)
  !(s.nxe && nx) && (!user || u) && !(s.smep && !user && u)

/-- Translate for a read (`wr = false`) or write. Kernel direct map (supervisor-only:
at CPL 3 it faults, as the direct-map PTEs have U clear); else a TLB hit with
sufficient permissions (a write to an entry whose cached D is clear re-walks to set D);
else walk (setting A bits), check permissions, set D on writes, fill (global leaves under
`GTAG`). Returns the physical address or a fault, the new TLB, the walk loads and the
new memory. -/
def xmiss (s : MSt) (va : Nat) (wr : Bool) :
    Option Nat × (Nat → Nat → Option Nat) × Nat × (Nat → Nat) :=
  let r := walkFrom s va
  match r.1 with
  | none => (none, s.tlb, r.2.1, r.2.2)
  | some L =>
    if allowed s wr L.w L.u L.pk then
      (some (L.frame + va % 4096),
        fun q v => if q = (if L.g then GTAG else pcid s) ∧ v = vpn va
          then some (enc L (wr || dBit (r.2.2 L.addr))) else s.tlb q v,
        r.2.1, if wr then upd r.2.2 L.addr (setD (r.2.2 L.addr)) else r.2.2)
    else (none, s.tlb, r.2.1, r.2.2)

/-- Usable TLB hit: present, and for writes the cached D bit is set. -/
def hitOk (s : MSt) (va : Nat) (wr : Bool) : Bool :=
  match look s.tlb (pcid s) (vpn va) with
  | some v => !wr || dBit v
  | none => false

def xlate (s : MSt) (va : Nat) (wr : Bool) :
    Option Nat × (Nat → Nat → Option Nat) × Nat × (Nat → Nat) :=
  if KBASE ≤ va then
    (if s.cpl = 3 then none else some (va - KBASE), s.tlb, 0, s.mem) else
  if hitOk s va wr then
    let v := (look s.tlb (pcid s) (vpn va)).getD 0
    ((if allowed s wr (wBit v) (uBit v) (pkOf v) then some (fr v + va % 4096) else none),
      s.tlb, 0, s.mem)
  else xmiss s va wr

/-- User-range accesses go through the data cache; kernel direct-map accesses are not
modeled through it. -/
def dcAcc (s : MSt) (va pa : Nat) : Nat → Option Nat :=
  if KBASE ≤ va then s.dc else dupd s.dc (cset pa) (some (ctag pa))
def dcMiss (s : MSt) (va pa : Nat) : Nat := if KBASE ≤ va then 0 else dmissOf s.dc pa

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
  | .ld rd ra, s => match xlate s (s.reg ra) false with
    | (some pa, t, w, m) => ({ s with reg := upd s.reg rd (m pa), tlb := t, mem := m, psc := fillPsc s (s.reg ra), dc := dcAcc s (s.reg ra) pa }, cv 1 1 1 0 0 w 0 0 + cd (dcMiss s (s.reg ra) pa))
    | (none, t, w, m) => ({ s with tlb := t, mem := m, psc := fillPsc s (s.reg ra) },
        cv 1 0 0 0 0 w 0 0)
  | .st ra rs, s => match xlate s (s.reg ra) true with
    | (some pa, t, w, m) => ({ s with mem := upd m pa (s.reg rs), tlb := t, psc := fillPsc s (s.reg ra), dc := dcAcc s (s.reg ra) pa }, cv 1 1 0 (if PT ≤ pa then 1 else 0) 0 w 0 0 + cd (dcMiss s (s.reg ra) pa))
    | (none, t, w, m) => ({ s with tlb := t, mem := m, psc := fillPsc s (s.reg ra) },
        cv 1 0 0 0 0 w 0 0)
  | .movCr3 rs, s => let v := s.reg rs
      let c := v % 2 ^ 63
      ({ s with cr3 := c, tlb := if v / 2 ^ 63 % 2 = 1 then s.tlb else invPcid s.tlb (c % 4096), psc := if v / 2 ^ 63 % 2 = 1 then s.psc else pscInv s.psc (c % 4096) },
        cv 1 0 0 0 1 0 0 0)
  | .invlpg ra, s =>
      ({ s with tlb := invPage (invPage s.tlb (pcid s) (vpn (s.reg ra))) GTAG (vpn (s.reg ra)), psc := pscInv s.psc (pcid s) },
        cv 1 0 0 0 1 0 0 0)
  | .invpcid ty rq ra, s =>
      ({ s with tlb := if ty = 0 then invPage s.tlb (s.reg rq % 4096) (vpn (s.reg ra))
          else if ty = 1 then invPcid s.tlb (s.reg rq % 4096)
          else if ty = 2 then fun _ _ => none
          else fun q v => if q = GTAG then s.tlb q v else none, psc := if ty ≤ 1 then pscInv s.psc (s.reg rq % 4096) else fun _ _ _ => none },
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

/-- A walk reads between 1 and `l + 1` entries. -/
theorem walkL_len (va : Nat) : ∀ l b w u x mem,
    1 ≤ (walkL va l b w u x mem).2.1 ∧ (walkL va l b w u x mem).2.1 ≤ l + 1
  | 0, b, w, u, x, mem => by rw [walkL]; split <;> simp
  | l + 1, b, w, u, x, mem => by
    rw [walkL]; split
    · simp only; split
      · simp
      · have := walkL_len va l (nextBase (mem (b + idx va (l + 1))))
          (w && wBit (mem (b + idx va (l + 1)))) (u && uBit (mem (b + idx va (l + 1))))
          (x || xdBit (mem (b + idx va (l + 1))))
          (upd mem (b + idx va (l + 1)) (setA (mem (b + idx va (l + 1)))))
        simp only; omega
    · simp

theorem setA_AD (e : Nat) : AD (setA e) := by
  unfold setA AD aBit; split <;> simp_all <;> omega

theorem setD_AD (e : Nat) : AD (setD e) := by
  unfold setD AD dBit; split <;> simp_all <;> omega

theorem setD_dBit (e : Nat) : dBit (setD e) = true := by
  unfold setD dBit; split <;> simp_all <;> omega

/-- Memory changes only by hardware-set A/D bits. -/
def ADonly (m m' : Nat → Nat) : Prop := ∀ a, m' a = m a ∨ AD (m' a)

theorem ADonly_refl (m : Nat → Nat) : ADonly m m := fun _ => Or.inl rfl

theorem ADonly_trans {m1 m2 m3 : Nat → Nat} (h1 : ADonly m1 m2) (h2 : ADonly m2 m3) : ADonly m1 m3 :=
  fun a => by
    rcases h2 a with h | h
    · rcases h1 a with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h ▸ h')
    · exact Or.inr h

theorem ADonly_upd {m : Nat → Nat} {a v : Nat} (hv : AD v) : ADonly m (upd m a v) := fun x => by
  simp only [upd]; split
  · exact Or.inr hv
  · exact Or.inl rfl

/-- The walk only sets A bits. -/
theorem walkL_AD (va : Nat) : ∀ l b w u x mem, ADonly mem (walkL va l b w u x mem).2.2
  | 0, b, w, u, x, mem => by
    rw [walkL]; split
    · exact ADonly_upd (setA_AD _)
    · exact ADonly_refl _
  | l + 1, b, w, u, x, mem => by
    rw [walkL]; split
    · simp only; split
      · exact ADonly_upd (setA_AD _)
      · exact ADonly_trans (ADonly_upd (setA_AD _)) (walkL_AD va l _ _ _ _ _)
    · exact ADonly_refl _

theorem xmiss_AD (s : MSt) (va : Nat) (wr : Bool) : ADonly s.mem (xmiss s va wr).2.2.2 := by
  have hw : ADonly s.mem (walkFrom s va).2.2 := walkL_AD va _ _ _ _ _ s.mem
  unfold xmiss; generalize walkFrom s va = r at *
  rcases r with ⟨_ | L, c, m⟩
  · exact hw
  · dsimp only; split
    · cases wr
      · exact hw
      · exact ADonly_trans hw (ADonly_upd (setD_AD _))
    · exact hw

theorem xlate_AD (s : MSt) (va : Nat) (wr : Bool) : ADonly s.mem (xlate s va wr).2.2.2 := by
  unfold xlate; split
  · exact ADonly_refl _
  · split
    · exact ADonly_refl _
    · exact xmiss_AD s va wr

theorem hitOk_none (s : MSt) (va : Nat) (wr : Bool) (h : look s.tlb (pcid s) (vpn va) = none) :
    hitOk s va wr = false := by simp [hitOk, h]

theorem xlate_miss (s : MSt) (va : Nat) (wr : Bool) (hk : va < KBASE)
    (hm : look s.tlb (pcid s) (vpn va) = none) : xlate s va wr = xmiss s va wr := by
  simp [xlate, Nat.not_le.mpr hk, hitOk_none s va wr hm]

/-- A TLB miss costs between 1 and 4 page-table loads (4 for 4 KiB, 3 for 2 MiB, 2 for
1 GiB pages, fewer on a fault). -/
theorem miss_walks (s : MSt) (va : Nat) (wr : Bool) (hk : va < KBASE)
    (hm : look s.tlb (pcid s) (vpn va) = none) :
    1 ≤ (xlate s va wr).2.2.1 ∧ (xlate s va wr).2.2.1 ≤ 4 := by
  have h1 := walkL_len va (start s va).1 (start s va).2.1 (start s va).2.2.1 (start s va).2.2.2.1
    (start s va).2.2.2.2 s.mem
  have h2 := start_le s va
  have : 1 ≤ (walkFrom s va).2.1 ∧ (walkFrom s va).2.1 ≤ 4 := by unfold walkFrom; dsimp only; omega
  rw [xlate_miss s va wr hk hm]; unfold xmiss at *
  generalize walkFrom s va = r at *
  rcases r with ⟨_ | L, c, m⟩
  · exact this
  · dsimp only; split <;> exact this

/-- A read hit (own PCID or global) with sufficient cached permissions does not walk
and returns the cached frame (possibly stale: stores do not update the TLB). -/
theorem hit_nowalk (s : MSt) (va f : Nat) (hk : va < KBASE) (hh : look s.tlb (pcid s) (vpn va) = some f)
    (ha : allowed s false (wBit f) (uBit f) (pkOf f) = true) :
    xlate s va false = (some (fr f + va % 4096), s.tlb, 0, s.mem) := by
  have ho : hitOk s va false = true := by simp [hitOk, hh]
  simp only [xlate, Nat.not_le.mpr hk, if_false, ho, if_true, hh, Option.getD_some, ha]

/-- A write through a read-only mapping (W clear at any level) faults on a miss. -/
theorem ro_write_faults (s : MSt) (va : Nat) (L : Leaf) (c : Nat) (m : Nat → Nat) (hk : va < KBASE)
    (hm : look s.tlb (pcid s) (vpn va) = none) (hw : walkFrom s va = (some L, c, m))
    (hL : L.w = false) : (xlate s va true).1 = none := by
  rw [xlate_miss s va true hk hm]; unfold xmiss; rw [hw]
  simp [allowed, hL]

/-- A user access to a supervisor mapping (U clear at any level) faults on a miss. -/
theorem user_sup_faults (s : MSt) (va : Nat) (wr : Bool) (L : Leaf) (c : Nat) (m : Nat → Nat)
    (hk : va < KBASE) (hu : s.cpl = 3)
    (hm : look s.tlb (pcid s) (vpn va) = none) (hw : walkFrom s va = (some L, c, m))
    (hL : L.u = false) : (xlate s va wr).1 = none := by
  rw [xlate_miss s va wr hk hm]; unfold xmiss; rw [hw]
  simp [allowed, hL, hu]

/-- A denied access on a TLB miss faults. -/
theorem miss_denied (s : MSt) (va : Nat) (wr : Bool) (L : Leaf) (c : Nat) (m : Nat → Nat)
    (hk : va < KBASE) (hm : look s.tlb (pcid s) (vpn va) = none)
    (hw : walkFrom s va = (some L, c, m)) (hd : allowed s wr L.w L.u L.pk = false) :
    (xlate s va wr).1 = none := by
  rw [xlate_miss s va wr hk hm]; unfold xmiss; rw [hw]; simp [hd]

/-- A denied access on a usable TLB hit faults (the cached permissions are rechecked,
and PKRU/SMAP state is read live, so changing PKRU needs no TLB flush). -/
theorem hit_denied (s : MSt) (va f : Nat) (wr : Bool) (hk : va < KBASE)
    (hh : look s.tlb (pcid s) (vpn va) = some f) (ho : hitOk s va wr = true)
    (hd : allowed s wr (wBit f) (uBit f) (pkOf f) = false) : (xlate s va wr).1 = none := by
  simp [xlate, Nat.not_le.mpr hk, ho, hh, hd]

/-- SMAP: a supervisor data access to a user page faults when RFLAGS.AC is clear. -/
theorem smap_denies (s : MSt) (wr w : Bool) (pk : Nat) (hc : s.cpl ≠ 3) (hs : s.smap = true)
    (ha : s.ac = false) : allowed s wr w true pk = false := by
  simp [allowed, hc, hs, ha]

/-- With RFLAGS.AC set (STAC), the supervisor may read a user page (key permitting). -/
theorem stac_allows (s : MSt) (pk : Nat) (hc : s.cpl ≠ 3) (ha : s.ac = true)
    (hp : s.pkru / 2 ^ (2 * pk) % 2 = 0) : allowed s false false true pk = true := by
  simp [allowed, hc, ha, hp]

/-- PKRU access-disable for a key blocks reads of user pages with that key. -/
theorem pkey_ad_denies (s : MSt) (wr w : Bool) (pk : Nat) (hp : s.pkru / 2 ^ (2 * pk) % 2 = 1) :
    allowed s wr w true pk = false := by
  simp [allowed, hp]

/-- PKRU write-disable blocks writes but not reads. -/
theorem pkey_wd_denies (s : MSt) (pk : Nat) (hp : s.pkru / 2 ^ (2 * pk + 1) % 2 = 1) :
    allowed s true true true pk = false := by
  simp [allowed, hp]

/-- Protection keys do not restrict supervisor pages. -/
theorem pkey_ignores_sup (s : MSt) (wr : Bool) (pk : Nat) (hc : s.cpl ≠ 3) :
    allowed s wr true false pk = true := by
  simp [allowed, hc]

/-- XD with EFER.NXE forbids instruction fetch. -/
theorem nx_denies (s : MSt) (u : Bool) (hn : s.nxe = true) : fetchAllowed s u true = false := by
  simp [fetchAllowed, hn]

/-- SMEP forbids supervisor fetches from user pages. -/
theorem smep_denies (s : MSt) (nx : Bool) (hc : s.cpl ≠ 3) (hs : s.smep = true) :
    fetchAllowed s true nx = false := by
  simp [fetchAllowed, hc, hs]

/-- Concrete walk with XD in the PD entry only and key 5 in the leaf: XD propagates
down (ORed), the key comes from the leaf, and the frame ignores bits 52..63. -/
theorem walk_example_xd_pk :
    let r := walk (fun a => if a = 0x1000 then 0x2007 else if a = 0x2000 then 0x3007
      else if a = 0x3000 then 2 ^ 63 + 0x4007 else if a = 0x4000 then 5 * 2 ^ 59 + 0x5007 else 0)
      0x1000 0x123
    r.1.map (fun L => (L.frame, L.nx, L.pk)) = some (0x5000, true, 5) := by decide

/-- A permitted store that walks sets the dirty bit of the leaf entry. -/
theorem store_sets_D (s : MSt) (va : Nat) (L : Leaf) (c : Nat) (m : Nat → Nat) (hk : va < KBASE)
    (hm : look s.tlb (pcid s) (vpn va) = none) (hw : walkFrom s va = (some L, c, m))
    (ha : allowed s true L.w L.u L.pk = true) :
    dBit ((xlate s va true).2.2.2 L.addr) = true := by
  rw [xlate_miss s va true hk hm]; unfold xmiss; rw [hw]
  simp [ha, upd, setD_dBit]

/-- Concrete 4 KiB walk: PML4 at `0x1000`, PDPT `0x2000`, PD `0x3000`, PT `0x4000`, all
indexing entry 0 and writable/user, mapping virtual page 0 to frame `0x5000`, 4 loads;
the walk sets A in the PML4 entry (`0x2007` becomes `0x2027`). -/
theorem walk_example :
    let M := fun a => if a = 0x1000 then 0x2007 else if a = 0x2000 then 0x3007
      else if a = 0x3000 then 0x4007 else if a = 0x4000 then 0x5007 else 0
    let r := walk M 0x1000 0x123
    (r.1.map (fun L => (L.frame, L.w, L.u, L.g)), r.2.1, r.2.2 0x1000) =
      (some (0x5000, true, true, false), 4, 0x2027) := by decide

/-- Concrete 2 MiB page with `G` set: the PD entry has `PS` (bit 7) and `G` (bit 8), and
`W` clear; virtual `0x3456` lands in 4 KiB piece 3 of the large frame at `0x200000`;
3 loads; read-only. -/
theorem walk_example_2m :
    let r := walk (fun a => if a = 0x1000 then 0x2007 else if a = 0x2000 then 0x3007
      else if a = 0x3000 then 0x200000 + 0x185 else 0) 0x1000 0x3456
    (r.1.map (fun L => (L.frame, L.w, L.g)), r.2.1) = (some (0x203000, false, true), 3) := by decide

/-- Concrete 1 GiB page: `PS` in the PDPT entry ends the walk after 2 loads. -/
theorem walk_example_1g :
    let r := walk (fun a => if a = 0x1000 then 0x2007 else if a = 0x2000 then 0x40000000 + 0x87 else 0)
      0x1000 0x5000
    (r.1.map (fun L => L.frame), r.2.1) = (some 0x40005000, 2) := by decide

/-- A non-present PML4 entry faults after one load and changes nothing. -/
theorem walk_notpresent (mem : Nat → Nat) (r va : Nat) (h : present (mem (r + idx va 3)) = false) :
    walk mem r va = (none, 1, mem) := by
  simp [walk, walkL, h]

/-- A PDE-cache hit starts the walk at the page table: the walk reads only the PT
entry, whatever the upper-level entries now say (they may have been rewritten since the
cache was filled; only an invalidation makes the change visible). -/
theorem psc_hit_ignores_upper (s : MSt) (va b : Nat) (w u x : Bool)
    (h : s.psc (pcid s) 0 (pkey va 0) = some (b, w, u, x)) :
    walkFrom s va = walkL va 0 b w u x s.mem := by
  simp [walkFrom, start, h]

/-- So a PDE-cache hit costs exactly one page-table load. -/
theorem psc_hit_one_load (s : MSt) (va b : Nat) (w u x : Bool)
    (h : s.psc (pcid s) 0 (pkey va 0) = some (b, w, u, x)) : (walkFrom s va).2.1 = 1 := by
  rw [psc_hit_ignores_upper s va b w u x h]
  have := walkL_len va 0 b w u x s.mem; omega

/-- With an empty cache for the current PCID the walk starts at the root. -/
theorem psc_empty_root (s : MSt) (va : Nat) (h : ∀ k key, s.psc (pcid s) k key = none) :
    walkFrom s va = walk s.mem (root s) va := by
  simp [walkFrom, start, walk, h]

/-- `INVLPG` drops every paging-structure-cache entry of the current PCID. -/
theorem invlpg_clears_psc (ra : Nat) (s : MSt) (k key : Nat) :
    (step (.invlpg ra) s).1.psc (pcid s) k key = none := by
  simp [step, pscInv]

/-- A flushing `MOV CR3` drops the new PCID's paging-structure-cache entries; with the
no-flush bit they are kept. -/
theorem movCr3_psc (rs : Nat) (s : MSt) (k key : Nat) :
    (step (.movCr3 rs) s).1.psc (s.reg rs % 2 ^ 63 % 4096) k key =
      if s.reg rs / 2 ^ 63 % 2 = 1 then s.psc (s.reg rs % 2 ^ 63 % 4096) k key else none := by
  simp only [step]; split <;> simp [pscInv]

/-- `INVPCID` types 2 and 3 drop all paging-structure-cache entries. -/
theorem invpcid_all_clears_psc (ty rq ra : Nat) (h : 2 ≤ ty) (s : MSt) (q k key : Nat) :
    (step (.invpcid ty rq ra) s).1.psc q k key = none := by
  simp [step, show ¬ ty ≤ 1 by omega]

/-! ### Atomic A/D updates

The SDM requires the processor to set A/D with a locked read-modify-write of the entry's
*current* value. Model one interleaving point: software stores `v` to the entry between
the walker's read (which saw `e`) and its update. -/

/-- Locked RMW: set A on whatever the entry holds now. -/
def adAtomic (mem : Nat → Nat) (a : Nat) : Nat → Nat := upd mem a (setA (mem a))
/-- Non-atomic write-back of the value the walker read. -/
def adPlain (mem : Nat → Nat) (a e : Nat) : Nat → Nat := upd mem a (setA e)

/-- The atomic update keeps an interleaved software store (only A is added). -/
theorem ad_atomic_keeps_store (mem : Nat → Nat) (a v : Nat) :
    adAtomic (upd mem a v) a a = setA v := by simp [adAtomic, upd]

/-- The plain write-back loses it: software clears `P` (unmaps) after the walker read a
present entry, and the plain update re-maps the page. -/
theorem ad_plain_loses_store :
    adPlain (upd (fun _ => 0) 0 0) 0 0x5001 0 ≠ 0 ∧ adAtomic (upd (fun _ => 0) 0 0) 0 0 = setA 0 := by
  decide

/-- The model's walker is atomic: within a step it reads and updates the same value, so
each A update equals the locked RMW. -/
theorem walkL_atomic_leaf (va b : Nat) (w u x : Bool) (mem : Nat → Nat)
    (hp : present (mem (b + idx va 0)) = true) :
    (walkL va 0 b w u x mem).2.2 = adAtomic mem (b + idx va 0) := by
  rw [walkL]; simp [hp, adAtomic]

/-! ## Drop-in facts for the lower-bound library -/

theorem xlate_keeps (s : MSt) (va : Nat) (wr : Bool) (q v : Nat) (h : s.tlb q v ≠ none) :
    (xlate s va wr).2.1 q v ≠ none := by
  unfold xlate
  split
  · exact h
  · split
    · exact h
    · unfold xmiss; generalize walkFrom s va = r
      rcases r with ⟨_ | L, c, m⟩
      · exact h
      · dsimp only; split
        · dsimp only; split <;> (split <;> first | exact h | simp)
        · exact h

/-- No TLB-control instruction ⇒ CR3 unchanged and no TLB entry disappears (walks only fill). -/
theorem noflush_tlb (o : Insn) (s : MSt) (h : (step o s).2.get .flush = 0) :
    (step o s).1.cr3 = s.cr3 ∧ ∀ q v, s.tlb q v ≠ none → (step o s).1.tlb q v ≠ none := by
  cases o with
  | ld rd ra =>
    simp only [step]; split <;> rename_i heq <;>
      exact ⟨rfl, fun q v hv => by
        have := xlate_keeps s (s.reg ra) false q v hv; rw [heq] at this; exact this⟩
  | st ra rs =>
    simp only [step]; split <;> rename_i heq <;>
      exact ⟨rfl, fun q v hv => by
        have := xlate_keeps s (s.reg ra) true q v hv; rw [heq] at this; exact this⟩
  | wrmsr => simp only [step]; split <;> (try split) <;> exact ⟨rfl, fun _ _ h => h⟩
  | movCr3 | invlpg | invpcid => simp [step, cv] at h
  | _ => exact ⟨rfl, fun _ _ h => h⟩

/-- No page-table write ⇒ the page-table region changes only by hardware A/D bits. -/
theorem noptw_pt (o : Insn) (s : MSt) (h : (step o s).2.get .ptWrite = 0) :
    ∀ a, PT ≤ a → (step o s).1.mem a = s.mem a ∨ AD ((step o s).1.mem a) := by
  intro a ha
  cases o with
  | st ra rs =>
    have hx := xlate_AD s (s.reg ra) true a
    simp only [step] at h ⊢
    split at h <;> rename_i heq <;> simp only [heq] at h hx ⊢
    · simp only [cv] at h
      split at h
      · cases h
      · simp only [upd]; split
        · subst_vars; omega
        · exact hx
    · exact hx
  | ld rd ra =>
    have hx := xlate_AD s (s.reg ra) false a
    simp only [step]; split <;> rename_i heq <;> simp only [heq] at hx ⊢ <;> exact hx
  | wrmsr => simp only [step]; split <;> (try split) <;> exact Or.inl rfl
  | _ => exact Or.inl rfl

/-- Every page-table write is a memory access. -/
theorem ptw_le_line (o : Insn) (s : MSt) : (step o s).2.get .ptWrite ≤ (step o s).2.get .line := by
  cases o <;> simp only [step] <;> (try split) <;> (try split) <;> simp only [cv, cd, Cost.add_get, Nat.add_zero] <;> (try split) <;> omega

/-- Every TLB-control instruction is an instruction. -/
theorem flush_le_insn (o : Insn) (s : MSt) : (step o s).2.get .flush ≤ (step o s).2.get .insn := by
  cases o <;> simp only [step] <;> (try split) <;> (try split) <;> simp [cv, cd]

theorem fp_le_insn (o : Insn) (s : MSt) :
    (step o s).2.get .flush + (step o s).2.get .ptWrite ≤ (step o s).2.get .insn := by
  cases o <;> simp only [step] <;> (try split) <;> (try split) <;> simp only [cv, cd, Cost.add_get, Nat.add_zero] <;> (try split) <;> omega

/-! ## `snapshot` on x86

The workspace's leaf entry sits at physical `PT + p`, reached through the direct map.
Shipped code:

    mov  r1, KBASE+PT+p
    mov  r2, RO
    mov  [r1], r2
    mov  r3, p<<12
    invlpg [r3]

Spec: when run in supervisor mode (`cpl ≠ 3`), the entry is read-only and no TLB entry
(current PCID or global) maps page `p`. The premise is needed: the direct map is
supervisor-only, so at CPL 3 the store faults. -/

namespace Snapshot

def RO : Nat := 1

def code (p : Nat) : Prog Insn MSt :=
  .seq (.op (.mov 1 (KBASE + (PT + p)))) (.seq (.op (.mov 2 RO))
    (.seq (.op (.st 1 2)) (.seq (.op (.mov 3 (p * 4096))) (.op (.invlpg 3)))))

def spec (p : Nat) : MSt → MSt → Prop := fun s s' => s.cpl ≠ 3 → s'.mem (PT + p) = RO ∧ look s'.tlb (pcid s') p = none

theorem meets (p : Nat) : Meets Machine (spec p) (code p) := by
  intro s hc
  have hk : KBASE ≤ KBASE + (PT + p) := Nat.le_add_right _ _
  simp [spec, hc, post, code, exec, seqC, step, upd, xlate, hk, invPage, vpn, pcid, look]

/-- Cost of `code p`: at CPL 3 the direct-map store faults (no line, no page-table write). -/
def costOf (s : MSt) : Cost Res :=
  if s.cpl = 3 then cv 5 0 0 0 1 0 0 0 else cv 5 1 0 1 1 0 0 0

theorem cost_exact (p : Nat) (s : MSt) : cost Machine (code p) s = costOf s := by
  apply Cost.ext; funext r
  have hk : KBASE ≤ KBASE + (PT + p) := Nat.le_add_right _ _
  have : PT ≤ PT + p := Nat.le_add_right _ _
  unfold costOf
  by_cases hc : s.cpl = 3 <;>
  cases r <;> simp [cost, code, exec, seqC, step, cv, cd, dcMiss, upd, xlate, hk, this, hc]

/-- `code p` at CPL 3 faults and leaves memory and CPL unchanged. -/
theorem user_post (p : Nat) (s : MSt) (hc : s.cpl = 3) :
    (post Machine (code p) s).mem = s.mem ∧ (post Machine (code p) s).cpl = s.cpl := by
  have hk : KBASE ≤ KBASE + (PT + p) := Nat.le_add_right _ _
  simp [post, code, exec, seqC, step, upd, xlate, hk, hc]

theorem cpl_post (p : Nat) (s : MSt) : (post Machine (code p) s).cpl = s.cpl := by
  have hk : KBASE ≤ KBASE + (PT + p) := Nat.le_add_right _ _
  by_cases hc : s.cpl = 3 <;> simp [post, code, exec, seqC, step, upd, xlate, hk, hc]

/-- The lower bound applies to supervisor-mode starts (`cpl ≠ 3`), where `spec` binds. -/
def Needed (p : Nat) (s : MSt) : Prop :=
  s.mem (PT + p) ≠ RO ∧ look s.tlb (pcid s) p ≠ none ∧ s.cpl ≠ 3

theorem needs_flush (p : Nat) (Q : Prog Insn MSt) (hQ : Meets Machine (spec p) Q) (s : MSt)
    (hs : Needed p s) : 1 ≤ (cost Machine Q s).get .flush := by
  apply Nat.pos_of_ne_zero; intro h0
  have hp := zero_preserves step .flush
    (fun a b => b.cr3 = a.cr3 ∧ ∀ q v, a.tlb q v ≠ none → b.tlb q v ≠ none)
    (fun _ => ⟨rfl, fun _ _ h => h⟩)
    (fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, fun q v h => h2.2 q v (h1.2 q v h)⟩)
    (fun o s h => noflush_tlb o s h) Q s h0
  obtain ⟨_, hn⟩ := hQ s hs.2.2
  have hpc : pcid (post Machine Q s) = pcid s := by simp only [pcid]; rw [show (post Machine Q s).cr3 = s.cr3 from hp.1]
  rw [hpc] at hn
  apply hs.2.1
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
  have hpt := zero_preserves step .ptWrite
    (fun a b => ∀ x, PT ≤ x → b.mem x = a.mem x ∨ AD (b.mem x))
    (fun _ _ _ => Or.inl rfl)
    (fun _ _ _ h1 h2 x hx => by
      rcases h2 x hx with h | h
      · rcases h1 x hx with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (h ▸ h')
      · exact Or.inr h)
    (fun o s h => noptw_pt o s h) Q s h0
  have hro := (hQ s hs.2.2).1
  rcases hpt _ (Nat.le_add_right PT p) with h | h
  · exact hs.1 (h.symm.trans hro)
  · have h' : AD RO := (show (exec step Q s).1.mem (PT + p) = RO from hro) ▸ h
    simp [AD, RO] at h'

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
  if s.mem (PT + p) ≠ RO ∧ look s.tlb (pcid s) p ≠ none ∧ s.cpl ≠ 3 then cv 2 1 0 1 1 0 0 0 else 0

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
  have hs' : s.mem (PT + p) ≠ RO ∧ look s.tlb (pcid s) p ≠ none ∧ s.cpl ≠ 3 := hs
  rw [cost_exact]; unfold lb costOf; rw [if_pos hs', if_neg hs'.2.2]; cases r <;> simp_all [cv]

/-! ## The VM layer callers see -/

inductive VMOp | snapshot

/-- VM state: the entry value and whether the caller runs at CPL 3 (where the
supervisor-only direct-map store faults and the entry is unchanged). -/
def VM (_p : Nat) : Iface Res where
  Op := VMOp
  St := Nat × Bool
  step _ mu :=
    if mu.2 then (mu, cv 5 0 0 0 1 0 0 0) else ((RO, mu.2), cv 5 1 0 1 1 0 0 0)

def vmImpl (p : Nat) : Impl (VM p) Machine where
  abs t := (t.mem (PT + p), decide (t.cpl = 3))
  code | .snapshot => code p
  exact o t := by
    cases o
    refine ⟨?_, ?_⟩
    · show ((post Machine (code p) t).mem (PT + p), decide ((post Machine (code p) t).cpl = 3)) = _
      rw [cpl_post]
      by_cases hc : t.cpl = 3
      · simp [VM, hc, (user_post p t hc).1]
      · simp [VM, hc, (meets p t hc).1]
    · show cost Machine (code p) t = _
      rw [cost_exact]; unfold costOf; by_cases hc : t.cpl = 3 <;> simp [VM, hc]

/-- Any caller program, compiled to x86, costs exactly its VM-level cost. -/
theorem caller_cost (p : Nat) (P : Prog VMOp (Nat × Bool)) (t : MSt) :
    cost Machine ((vmImpl p).compile P) t =
      cost (VM p) P (t.mem (PT + p), decide (t.cpl = 3)) :=
  (vmImpl p).cost_compile P t

end Snapshot

end FormLang.X86
