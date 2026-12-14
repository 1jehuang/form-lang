import FormLang.Architecture.ServicePilotWitnessElf
import FormLang.Architecture.ServicePilotEntryB

/-! Saved IRET frame fields (CS / RFLAGS / RSP / SS) of both tenants from the real
`pilot.elf` bytes, and an IRETQ descriptor / canonical-address check against the
pilot GDT.

Image facts (all `decide +kernel` over `ServicePilotWitnessElf.pilot`, no fixture):

* Tenant A (`frame false = 0x10cf50`): the staging code of `enter_guest`, file
  `0x1468..0x14e4` (VA `0x100468..0x1004e4`), is decoded by `decode` (a local
  decoder for exactly the forms that occur: `MOV EDI, imm32`, `MOV [RDI+d8], r8/r9`,
  `MOV QWORD [RDI+d8/d32], imm32`, `CMP QWORD [abs32], imm8`, `JNE rel8`).
  `runAll` executes it along *every* branch outcome (both successors of each JNE).
  `stagingA`: all 4 paths reach the end, RDI is the decoded `0x10cf50` at every
  store, and the last writes to slots 17..21 are
  RIP ∈ {0x200000, 0x200009, 0x200019}, CS 0x23, RFLAGS 0x202, RSP 0x205000, SS 0x1b.
* Tenant B (`frame true = 0x116f50`): no code in the image writes B's frame with
  these immediates (the only `MOV ..., 0x23` store is A's staging above); B's
  frame is *initialized .data* of the image. `frameB_image`: the loaded image
  words (`byteImageMem pilot`, the same view `LoadedB` uses) at slots 17..21 are
  0x200000, 0x23, 0x202, 0x205000, 0x1b. `frameA_image` gives the same initial
  words for A.
* GDT: `lgdt_bytes` decodes `LGDT [disp32]` at file 0x1012 (32-bit mode,
  ModRM 0x15 = absolute disp32) to the GDTR at 0x1010a8; `gdtr` reads limit 0x37,
  base 0x101070; `gdt34` reads descriptors 3 (0x00cff2000000ffff, DPL 3 data)
  and 4 (0x00affa000000ffff, DPL 3 64-bit code).

IRETQ model (`iretCheck`, Intel SDM IRET, 64-bit mode, return to outer level):
CS selector non-null, TI = 0, in GDT limit, RPL ≥ CPL, descriptor present, S = 1,
code type, DPL = RPL (non-conforming) or ≤ RPL (conforming), L = 1, D = 0;
since RPL(CS) > CPL: SS non-null, TI = 0, in limit, RPL(SS) = RPL(CS), present,
S = 1, writable data, DPL = RPL(CS); RFLAGS VM = 0 and bit 1 set; RIP canonical
(and, conservatively, RSP canonical). `iretOutcome` gives the new CPL, IF, IOPL.

Main results:
* `iret_pilot`: for every canonical RIP the pilot frame fields pass `iretCheck`
  against the image GDT at CPL 0, giving CPL 3, IF 1, IOPL 0.
* `iret_stagedA`, `iret_imageB`: the check passes on A's staged frame (every path)
  and on B's image frame.
* `cs_rpl_of_image`: any raw memory agreeing with the image at B's slot 18
  discharges `entryB_raw`'s CS premise; `entryB_image`: `entryB_raw` for any
  `LoadedB pilot raw` whose B slots 17..21 equal the image words (no `buildB`
  fixture), with `u` = those words and `iretCheck` passing; `entryB_cold`: the
  instance `raw = byteImageMem pilot`.

Assumptions / gaps (named exactly):
* the GDT in memory at IRETQ time equals the image bytes at 0x101070..0x1010a7
  and GDTR is the one loaded by the decoded LGDT (only the TSS descriptor bytes
  0x10109a..0x10109f are patched by `_start`, disjoint from entries 3/4; no proof
  that no other code writes the GDT or reloads GDTR);
* B's frame in memory equals its image words (true for the cold image; not
  proved preserved across A's run or B's own trap saves);
* A's staging uses the decoded control flow only (JNE targets inside the slice);
  RIP canonicity for an arbitrary fixture `entry q` stays a premise;
* the IRETQ model checks the fields above only: no accessed-bit update, no
  #NP/#SS/#GP error-code delivery, no segment-register reset or descriptor caching,
  no TSS RSP0 semantics. -/
namespace FormLang.Architecture.ServicePilotIretFields
open Sys.KBootPages (le)
open BootCacheWalk (byteImageMem)
open BootInterrupt (frame)
open ServicePilotWitnessElf (pilot pilotView)

/-! ### Image bytes as numbers -/

/-- Bytes of `pilot` from file offset `a` to `e` as naturals. -/
def bytesAt (a e : Nat) : List Nat := (pilot.extract a e).data.toList.map UInt8.toNat

/-- Little-endian number of `n` bytes from a list at `i`. -/
def leL (c : List Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => c.getD i 0 + 256 * leL c (i+1) n

/-! ### Staging decoder and all-paths runner -/

inductive Op where
  | movEdi (v : Nat)
  | stR (r d : Nat)
  | stI (d v : Nat)
  | cmp
  | jne (rel : Nat)
  deriving DecidableEq, Repr

/-- Sign-extend an imm32 to 64 bits. -/
def sx32 (v : Nat) : Nat := if v < 2^31 then v else v + 2^64 - 2^32

/-- Decode one instruction of the staging forms; returns the op and its length. -/
def decode (c : List Nat) (pc : Nat) : Option (Op × Nat) :=
  let g := fun k => c.getD (pc+k) 0
  if g 0 = 0xbf then some (.movEdi (leL c (pc+1) 4), 5)
  else if g 0 = 0x4c ∧ g 1 = 0x89 ∧ (g 2 = 0x47 ∨ g 2 = 0x4f) then
    some (.stR (8 + g 2 / 8 % 8) (g 3), 4)
  else if g 0 = 0x48 ∧ g 1 = 0xc7 ∧ g 2 = 0x47 then some (.stI (g 3) (sx32 (leL c (pc+4) 4)), 8)
  else if g 0 = 0x48 ∧ g 1 = 0xc7 ∧ g 2 = 0x87 then
    some (.stI (leL c (pc+3) 4) (sx32 (leL c (pc+7) 4)), 11)
  else if g 0 = 0x48 ∧ g 1 = 0x83 ∧ g 2 = 0x3c ∧ g 3 = 0x25 then some (.cmp, 9)
  else if g 0 = 0x75 ∧ g 1 < 128 then some (.jne (g 1), 2)
  else none

/-- A write: (address if RDI known, value if immediate). Newest first. -/
abbrev Writes := List (Option Nat × Option Nat)

/-- Execute from `pc` along every branch outcome. An outcome whose pc is not
`c.length` marks a decode failure or fuel exhaustion. -/
def runAll (c : List Nat) : Nat → Nat → Option Nat → Writes → List (Nat × Option Nat × Writes)
  | 0, pc, rdi, ws => [(pc, rdi, ws)]
  | fuel+1, pc, rdi, ws =>
    if pc = c.length then [(pc, rdi, ws)] else
    match decode c pc with
    | none => [(pc, rdi, ws)]
    | some (.movEdi v, n) => runAll c fuel (pc+n) (some v) ws
    | some (.stR _ d, n) => runAll c fuel (pc+n) rdi ((rdi.map (· + d), none) :: ws)
    | some (.stI d v, n) => runAll c fuel (pc+n) rdi ((rdi.map (· + d), some v) :: ws)
    | some (.cmp, n) => runAll c fuel (pc+n) rdi ws
    | some (.jne r, n) => runAll c fuel (pc+n) rdi ws ++ runAll c fuel (pc+n+r) rdi ws

/-- Most recent write to `a`. -/
def lastW (ws : Writes) (a : Nat) : Option (Option Nat) :=
  (ws.find? (·.1 = some a)).map (·.2)

def stagingSlice : List Nat := bytesAt 0x1468 0x14e4

/-- Every execution path of A's staging bytes ends at the slice end with RDI
= 0x10cf50 = `frame false`, and the saved IRET frame slots read as below. -/
theorem stagingA :
    frame false = 0x10cf50 ∧ (runAll stagingSlice 32 0 none []).length = 4 ∧
    ∀ o ∈ runAll stagingSlice 32 0 none [],
      o.1 = stagingSlice.length ∧ o.2.1 = some (frame false) ∧
      (lastW o.2.2 (frame false + 8*17) = some (some 0x200000) ∨
        lastW o.2.2 (frame false + 8*17) = some (some 0x200009) ∨
        lastW o.2.2 (frame false + 8*17) = some (some 0x200019)) ∧
      lastW o.2.2 (frame false + 8*18) = some (some 0x23) ∧
      lastW o.2.2 (frame false + 8*19) = some (some 0x202) ∧
      lastW o.2.2 (frame false + 8*20) = some (some 0x205000) ∧
      lastW o.2.2 (frame false + 8*21) = some (some 0x1b) := by
  simp only [stagingSlice, bytesAt, pilotView.extract]
  decide +kernel

/-! ### Image frame words -/

theorem frameB_image :
    frame true = 0x116f50 ∧
    byteImageMem pilot (frame true + 8*17) = 0x200000 ∧
    byteImageMem pilot (frame true + 8*18) = 0x23 ∧
    byteImageMem pilot (frame true + 8*19) = 0x202 ∧
    byteImageMem pilot (frame true + 8*20) = 0x205000 ∧
    byteImageMem pilot (frame true + 8*21) = 0x1b := by
  simp only [byteImageMem, pilotView.le]
  decide +kernel

theorem frameA_image :
    byteImageMem pilot (frame false + 8*17) = 0x200000 ∧
    byteImageMem pilot (frame false + 8*18) = 0x23 ∧
    byteImageMem pilot (frame false + 8*19) = 0x202 ∧
    byteImageMem pilot (frame false + 8*20) = 0x205000 ∧
    byteImageMem pilot (frame false + 8*21) = 0x1b := by
  simp only [byteImageMem, pilotView.le]
  decide +kernel

/-! ### GDT from the image -/

/-- `LGDT m16:32` with ModRM `0x15` (mod 00, reg 2, rm 101): absolute disp32 in
32-bit protected mode, where `_start` executes it. -/
def decodeLgdt (c : List Nat) : Option Nat :=
  if c.take 3 = [0x0f, 0x01, 0x15] then some (leL c 3 4) else none

/-- File offset of a VA in the second PT_LOAD (as `byteImageMem`). -/
def fileOf (va : Nat) : Nat := 8192 + (va - 257*4096)

theorem lgdt_bytes : decodeLgdt (bytesAt 0x1012 0x1019) = some 0x1010a8 := by
  simp only [decodeLgdt, bytesAt, pilotView.extract]
  decide +kernel

def gdtLimit : Nat := le pilot (fileOf 0x1010a8) 2
def gdtBase : Nat := le pilot (fileOf 0x1010a8 + 2) 4
/-- Descriptor `i` of the image GDT. -/
def gdt (i : Nat) : Nat := le pilot (fileOf gdtBase + 8*i) 8

theorem gdtr : gdtLimit = 0x37 ∧ gdtBase = 0x101070 := by
  simp only [gdtLimit, gdtBase, pilotView.le]
  decide +kernel

theorem gdt34 : gdt 3 = 0x00cff2000000ffff ∧ gdt 4 = 0x00affa000000ffff := by
  have hb := gdtr.2
  simp only [gdt, hb, pilotView.le]
  decide +kernel

/-- The TSS base patch of `_start` (bytes 0x10109a..0x10109f) misses entries 3, 4. -/
theorem tss_patch_apart : ∀ a, 0x10109a ≤ a → a < 0x1010a0 →
    ¬ (0x101070 + 8*3 ≤ a ∧ a < 0x101070 + 8*5) := by omega

/-! ### IRETQ checks -/

structure Fields where
  rip : Nat
  cs : Nat
  rflags : Nat
  rsp : Nat
  ss : Nat

def canonB (a : Nat) : Bool := a < 2^47 || (2^64 - 2^47 ≤ a && a < 2^64)

theorem canonB_iff (a : Nat) : canonB a = true ↔ Sys.X86Trap.canonical a := by
  simp [canonB, Sys.X86Trap.canonical]

def present (w : Nat) : Bool := (w >>> 47) % 2 == 1
def dpl (w : Nat) : Nat := (w >>> 45) % 4
def sBit (w : Nat) : Bool := (w >>> 44) % 2 == 1
def typ (w : Nat) : Nat := (w >>> 40) % 16
def lBit (w : Nat) : Bool := (w >>> 53) % 2 == 1
def dBit (w : Nat) : Bool := (w >>> 54) % 2 == 1

/-- Selector usable through the GDT: non-null, TI = 0, inside the limit. -/
def selOk (limit sel : Nat) : Bool := sel / 8 != 0 && sel / 4 % 2 == 0 && sel / 8 * 8 + 7 ≤ limit

/-- Segment and RFLAGS checks of IRETQ from 64-bit mode returning to an outer
level (RPL(CS) > CPL) with a 64-bit code segment. -/
def segOk (g : Nat → Nat) (limit cpl cs ss rflags : Nat) : Bool :=
  let c := g (cs / 8)
  let s := g (ss / 8)
  let rpl := cs % 4
  selOk limit cs && cpl < rpl && present c && sBit c && 8 ≤ typ c &&
    (if typ c / 4 % 2 == 1 then dpl c ≤ rpl else dpl c == rpl) &&
    lBit c && !dBit c &&
    selOk limit ss && ss % 4 == rpl && present s && sBit s && typ s < 8 && typ s / 2 % 2 == 1 &&
    dpl s == rpl &&
    (rflags >>> 17) % 2 == 0 && (rflags >>> 1) % 2 == 1

def iretCheck (g : Nat → Nat) (limit cpl : Nat) (f : Fields) : Bool :=
  segOk g limit cpl f.cs f.ss f.rflags && canonB f.rip && canonB f.rsp

/-- New CPL, IF and IOPL after a successful IRETQ from CPL 0. -/
def iretOutcome (f : Fields) : Nat × Nat × Nat := (f.cs % 4, (f.rflags >>> 9) % 2, (f.rflags >>> 12) % 4)

theorem segOk_pilot : segOk gdt gdtLimit 0 0x23 0x1b 0x202 = true := by
  have h := gdtr
  have h34 := gdt34
  simp only [segOk, h.1, h34.1, h34.2, show (0x23 : Nat) / 8 = 4 from rfl,
    show (0x1b : Nat) / 8 = 3 from rfl]
  decide

/-- Any canonical RIP with the pilot's CS/RFLAGS/RSP/SS passes IRETQ's checks
against the image GDT at CPL 0 and lands at CPL 3 with IF = 1, IOPL = 0. -/
theorem iret_pilot (rip : Nat) (h : Sys.X86Trap.canonical rip) :
    iretCheck gdt gdtLimit 0 ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = true ∧
    iretOutcome ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = (3, 1, 0) := by
  refine ⟨?_, show ((0x23 : Nat) % 4, (0x202 >>> 9) % 2, (0x202 >>> 12) % 4) = (3, 1, 0) by decide⟩
  simp only [iretCheck, segOk_pilot, (canonB_iff rip).mpr h, Bool.true_and, Bool.and_true]
  decide

/-- A's staged frame (every staging path) passes the IRETQ checks. -/
theorem iret_stagedA : ∀ o ∈ runAll stagingSlice 32 0 none [], ∃ rip,
    lastW o.2.2 (frame false + 8*17) = some (some rip) ∧
    iretCheck gdt gdtLimit 0 ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = true := by
  intro o ho
  obtain ⟨-, -, all⟩ := stagingA
  obtain ⟨-, -, h17, -⟩ := all o ho
  have c : ∀ r : Nat, r < 2^47 → Sys.X86Trap.canonical r := fun r hr => Or.inl hr
  rcases h17 with h | h | h <;> exact ⟨_, h, (iret_pilot _ (c _ (by omega))).1⟩

/-- B's image frame words pass the IRETQ checks. -/
theorem iret_imageB :
    iretCheck gdt gdtLimit 0
      ⟨byteImageMem pilot (frame true + 8*17), byteImageMem pilot (frame true + 8*18),
       byteImageMem pilot (frame true + 8*19), byteImageMem pilot (frame true + 8*20),
       byteImageMem pilot (frame true + 8*21)⟩ = true := by
  obtain ⟨-, h17, h18, h19, h20, h21⟩ := frameB_image
  rw [h17, h18, h19, h20, h21]
  exact (iret_pilot _ (Or.inl (by omega))).1

/-! ### Bridge to `ServicePilotEntryB` -/

/-- `entryB_raw`'s CS premise from the image word. -/
theorem cs_rpl_of_image {raw : Nat → Nat}
    (h : raw (frame true + 8*18) = byteImageMem pilot (frame true + 8*18)) :
    raw (frame true + 8*18) % 4 = 3 := by
  rw [h, frameB_image.2.2.1]

section bridge
open Backend.X64 X86 ServicePilotFrame ServicePilotIretLink ServicePilotTenantB
  ServicePilotGprRestore ServicePilotOnlyB ServicePilotOnlyBRestore
open BootCacheWalk (Ready)
open Sys.KBootPages (jobCR3)
open BootPair (token result)
open BootInterrupt (regs)

/-- Tenant B entry over any loaded memory whose B frame slots 17..21 hold the
image words (e.g. the cold image). The IRET words are B's image frame (RIP 0x200000,
CS 0x23, RFLAGS 0x202, RSP 0x205000, SS 0x1b) and pass the IRETQ
descriptor/canonical checks against the image GDT. -/
theorem entryB_image {raw : Nat → Nat} (l : LoadedB pilot raw)
    (fr : ∀ k, 17 ≤ k → k ≤ 21 → raw (frame true + 8*k) = byteImageMem pilot (frame true + 8*k))
    {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token true) :
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    ∃ s0 s u, pathT pilot ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k =
        some (s0, u) ∧
      restorePathB pilot raw k = some (s, u) ∧
      Ready pilot .b s ∧ s.cr3 = jobCR3 pilot .b ∧ s.cpl = 3 ∧
      u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) ∧
      iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true := by
  intro k
  obtain ⟨-, h17, h18, h19, h20, h21⟩ := frameB_image
  have r17 := (fr 17 (by omega) (by omega)).trans h17
  have r18 := (fr 18 (by omega) (by omega)).trans h18
  have r19 := (fr 19 (by omega) (by omega)).trans h19
  have r20 := (fr 20 (by omega) (by omega)).trans h20
  have r21 := (fr 21 (by omega) (by omega)).trans h21
  obtain ⟨-, -, -, s0, s, u, hT, -, hr, -, rd, c, lv, -, hu, sv⟩ :=
    ServicePilotEntryB.entryB_raw ServicePilotWitnessElf.pilot_check l
      (by rw [r18]) hit held
  have hu' : u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ := by
    rw [hu]; unfold ServicePilotOnlyBRestore.saved; rw [r17, r18, r19, r20, r21]
  refine ⟨s0, s, u, hT, hr, rd, c, lv, hu', sv, ?_⟩
  subst hu'
  exact (iret_pilot 0x200000 (Or.inl (by omega))).1

/-- Cold pilot memory instance of `entryB_image`. -/
theorem entryB_cold {z : XSt}
    (hit : Dispatch.Low.Hit z.m (8*result) false) (held : z.m.mem (8*result) = token true) :
    let raw := byteImageMem pilot
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    ∃ s0 s u, pathT pilot ((BootCallSite.reload ServicePilotPublishB.pilotSite z).r 0) raw k =
        some (s0, u) ∧
      restorePathB pilot raw k = some (s, u) ∧
      Ready pilot .b s ∧ s.cr3 = jobCR3 pilot .b ∧ s.cpl = 3 ∧
      u = ⟨0x200000, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
      (∀ g ∈ regs, s.reg g = saved raw (slotOf g)) ∧
      iretCheck gdt gdtLimit 0 ⟨u.rip, u.cs, u.rflags, u.rsp, u.ss⟩ = true :=
  entryB_image (loadedB_cold pilot) (fun _ _ _ => Eq.refl _) hit held

end bridge

#print axioms stagingA
#print axioms frameB_image
#print axioms gdt34
#print axioms iret_pilot
#print axioms iret_stagedA
#print axioms entryB_image
#print axioms entryB_cold

end FormLang.Architecture.ServicePilotIretFields
