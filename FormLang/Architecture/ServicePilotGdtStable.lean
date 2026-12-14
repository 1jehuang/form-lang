import FormLang.Architecture.ServicePilotIretFields
import FormLang.Architecture.ServicePilotEarlyPath
import FormLang.Architecture.ServicePilotStubScan
import FormLang.Architecture.ServicePilotStoreTargets

/-! GDT stability over the swept pilot code, discharging the GDT premise of
`ServicePilotIretFields.iret_pilot` for the swept paths.

Protected area `gdtArea` = `[0x101070, 0x1010b0)`: the 7-entry GDT
(0x101070..0x1010a8, limit 0x37) and the GDTR pseudo-descriptor at 0x1010a8.

Swept code (file offsets, from the existing sweeps):
* stubs 0x1223..0x123a (`ServicePilotStubScan`);
* common handler 0x1239..0x1307 (`ServicePilotHandler.check`, contains
  `ServicePilotEarlyPath` segA/segB 0x1239..0x1295);
* trace callee 0x1506..0x151d (`ServicePilotEarlyPath.segC`, `ServicePilotHandler`);
* A's staging 0x1468..0x14e4 (`ServicePilotIretFields.stagingA`);
* end_service 0x151d..0x15f9, failed 0x1629..0x1630, form_reset 0x16c0..0x1724
  and `.controller` 0x180a0..0x18dbf (`ServicePilotCommitBytes`).

Byte facts (`decide +kernel` over the real `pilot` bytes, independent of
instruction boundaries since every byte offset is scanned):
* `swept_scan`: in every swept range there is no `0F 01 /2` (LGDT, memory form)
  at any offset, no 4-byte window whose value lies in `gdtArea` (no absolute
  disp32 / imm32 pointer into the GDT), and no 4-byte window that, read as a
  RIP-relative disp32 followed by 0..4 immediate bytes, points into `gdtArea`.
  Hence the only LGDT is the one at file 0x1012 (`lgdt_bytes`), which is outside
  every swept range (`lgdt_unswept`).
* Register-pointer stores of the swept paths: A's staging writes only
  `0x10cf50 + d` (`staging_apart`, every path of `runAll`); the stubs store
  only 0x10cfd0/0x10cfc8 (`stub_apart`, from `StubScan.delivered`); the early
  handler path leaves every word of `gdtArea` unchanged (`early_keeps`, from
  `EarlyPath.path_frame`); the regions of `ServicePilotStoreTargets` (arenaA,
  frameA, savedSP, superStack, mailbox/staging of 0x11bba0) are apart from
  `gdtArea` (`targets_apart`). The `_start` TSS patch 0x10109a..0x1010a0 is the
  only known GDT write and misses entries 3, 4 (`tss_patch_apart`).

Composition: `ImageGdt m` says the word memory `m` agrees with
`byteImageMem pilot` on the GDT words of entries 3, 4 and on the GDTR word
(slot-indexed memories via `fun a => m (a / 8)`).
`iret_mem`: `ImageGdt m` gives `iretCheck` with descriptors and limit read from
`m`, CPL 3, IF 1, IOPL 0. `ImageGdt` is preserved by apart stores
(`stores_keep`), by A's staging (`staging_keeps`), the stubs (`stub_keeps`)
and the early path (`early_keeps`); also by the TSS patch (`tss_keeps`).

Unswept code (not covered here): `_start` (file 0x1000.., including the LGDT
at 0x1012 and the TSS patch), the handler tail 0x1307..0x1468 (the restore
slice 0x1310..0x1383 is pinned by `ServicePilotOnly.check` but not scanned
here), enter_guest outside the staging slice (0x140f..0x1468, 0x14e4..0x1506),
0x15f9..0x1629, 0x1630..0x16c0, form_reset tail after 0x1724, all other
`.text`/`.controller` bytes and guest code. Trusted: the swept ranges are the
only code executed between `_start`'s LGDT and the IRETQ (control-flow
coverage is from the sweeps' own premises), no DMA/guest write reaches the GDT
(guest side: `ServicePilotRestore.protected_region`), and the GDTR is changed
only by LGDT (no SMM/RSM, no VM exit). -/
namespace FormLang.Architecture.ServicePilotGdtStable
open ServicePilotIretFields
open BootCacheWalk (byteImageMem)
open ServicePilotWitnessElf (pilot pilotView)

/-! ### Protected area and swept ranges -/

def gdtLo : Nat := 0x101070
def gdtHi : Nat := 0x1010b0

def inArea (a : Nat) : Bool := gdtLo ≤ a && a < gdtHi

/-- `(file start, file end, VA of file start)` of every swept range. -/
def swept : List (Nat × Nat × Nat) :=
  [(0x1223, 0x123a, 0x100223), (0x1239, 0x1307, 0x100239), (0x1506, 0x151d, 0x100506),
   (0x1468, 0x14e4, 0x100468), (0x151d, 0x15f9, 0x10051d), (0x1629, 0x1630, 0x100629),
   (0x16c0, 0x1724, 0x1006c0), (0x180a0, 0x18dbf, 0x11d0a0)]

/-- LGDT memory form `0F 01 /2` (mod ≠ 3) at the head of the list. -/
def lgdtAt : List Nat → Bool
  | a :: b :: c :: _ => a == 0x0f && b == 0x01 && c / 8 % 8 == 2 && c / 64 != 3
  | _ => false

def noLgdt : List Nat → Bool
  | [] => true
  | l@(_ :: r) => !lgdtAt l && noLgdt r

/-- Little-endian 4-byte window at the head of the list. -/
def w4 : List Nat → Nat
  | a :: b :: c :: d :: _ => a + 256 * (b + 256 * (c + 256 * d))
  | _ => 0

/-- Window value `v` at VA `va` hits the area as an absolute value, or as a
RIP-relative disp32 followed by 0..4 immediate bytes (target
`(va + 4 + k + v) mod 2^32`, `k ≤ 4`; the area is far below 2^31 so the 32-bit
wrap matches sign extension). -/
def winHit (va v : Nat) : Bool :=
  inArea v || (let d := (va + 4 + v) % 2^32; gdtLo ≤ d + 4 && d < gdtHi)

def noRef : Nat → List Nat → Bool
  | _, [] => true
  | va, l@(_ :: r) => (r.length < 3 || !winHit va (w4 l)) && noRef (va + 1) r

def scanOk (r : Nat × Nat × Nat) : Bool :=
  noLgdt (bytesAt r.1 r.2.1) && noRef r.2.2 (bytesAt r.1 r.2.1)

private theorem scan0 : scanOk (0x1223, 0x123a, 0x100223) = true := by
  simp only [scanOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem scan1 : scanOk (0x1239, 0x1307, 0x100239) = true := by
  simp only [scanOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem scan2 : scanOk (0x1506, 0x151d, 0x100506) = true := by
  simp only [scanOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem scan3 : scanOk (0x1468, 0x14e4, 0x100468) = true := by
  simp only [scanOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem scan4 : scanOk (0x151d, 0x15f9, 0x10051d) = true := by
  simp only [scanOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem scan5 : scanOk (0x1629, 0x1630, 0x100629) = true := by
  simp only [scanOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem scan6 : scanOk (0x16c0, 0x1724, 0x1006c0) = true := by
  simp only [scanOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem scan7 : scanOk (0x180a0, 0x18dbf, 0x11d0a0) = true := by
  simp only [scanOk, bytesAt, pilotView.extract]
  decide +kernel

theorem swept_scan : swept.all scanOk = true := by
  simp only [swept, List.all_cons, List.all_nil, scan0, scan1, scan2, scan3, scan4, scan5,
    scan6, scan7, Bool.and_self]

/-- The decoded LGDT at file 0x1012..0x1019 lies in no swept range. -/
theorem lgdt_unswept : ∀ r ∈ swept, 0x1019 ≤ r.1 ∨ r.2.1 ≤ 0x1012 := by decide

theorem noLgdt_drop : ∀ (l : List Nat), noLgdt l = true → ∀ i, lgdtAt (l.drop i) = false
  | [], _, i => by simp [lgdtAt]
  | x :: r, h, i => by
    simp only [noLgdt, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases i with
    | zero => exact h.1
    | succ i => exact noLgdt_drop r h.2 i

/-- No LGDT occurrence, at any byte offset, in any swept range. -/
theorem no_lgdt_swept : ∀ r ∈ swept, ∀ i, lgdtAt ((bytesAt r.1 r.2.1).drop i) = false := by
  intro r hr
  have h := List.all_eq_true.mp swept_scan r hr
  simp only [scanOk, Bool.and_eq_true] at h
  exact noLgdt_drop _ h.1

/-! ### Register-pointer store targets -/

/-- Every write of every staging path has a known address, 8 bytes apart from the area. -/
def stagingOk : Bool :=
  (runAll stagingSlice 32 0 none []).all fun o =>
    o.2.2.all fun w => match w.1 with
      | some a => a + 8 ≤ gdtLo || gdtHi ≤ a
      | none => false

theorem staging_ok : stagingOk = true := by
  simp only [stagingOk, stagingSlice, bytesAt, pilotView.extract]
  decide +kernel

theorem staging_apart : ∀ o ∈ runAll stagingSlice 32 0 none [], ∀ w ∈ o.2.2,
    ∃ a, w.1 = some a ∧ (a + 8 ≤ gdtLo ∨ gdtHi ≤ a) := by
  intro o ho w hw
  have h := List.all_eq_true.mp (List.all_eq_true.mp staging_ok o ho) w hw
  revert h; cases w.1 <;> simp

theorem stub_apart (g : BootGate.Gate) (gf : Nat → Nat) (u : Sys.X86Trap.St)
    (top : 8*u.rsp0 = 0x10d000) :
    ∃ m, ServicePilotStubScan.run ServicePilotStubScan.code 3
        ⟨BootGate.base + BootGate.offset g, 8*(Sys.X86Trap.deliver (BootGate.base + BootGate.offset g) gf u).rsp, []⟩ = some m ∧
      ∀ p ∈ m.stores, gdtHi ≤ p.1 :=
  ⟨_, ServicePilotStubScan.delivered g gf u top, by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [gdtHi]⟩

open ServicePilotStoreTargets in
theorem targets_apart :
    [savedSP, superStack, arenaA, frameA, mailbox 0x11bba0, staging 0x11bba0].all
      (fun r => gdtHi ≤ r.1) = true := by decide

/-! ### Composition with `iret_pilot` -/

/-- Memory (word view, `m a` = 8-byte word at byte address `a`) agrees with
the image on GDT entries 3 (0x101088), 4 (0x101090) and the GDTR word 0x1010a8. -/
def ImageGdt (m : Nat → Nat) : Prop :=
  m 0x101088 = byteImageMem pilot 0x101088 ∧
  m 0x101090 = byteImageMem pilot 0x101090 ∧
  m 0x1010a8 = byteImageMem pilot 0x1010a8

theorem image_words :
    byteImageMem pilot 0x101088 = 0x00cff2000000ffff ∧
    byteImageMem pilot 0x101090 = 0x00affa000000ffff ∧
    byteImageMem pilot 0x1010a8 % 2^16 = 0x37 := by
  simp only [byteImageMem, pilotView.le]
  decide +kernel

/-- The memory words are the image GDT descriptors and limit of `iret_pilot`. -/
theorem image_gdt : byteImageMem pilot 0x101088 = gdt 3 ∧ byteImageMem pilot 0x101090 = gdt 4 ∧
    byteImageMem pilot 0x1010a8 % 2^16 = gdtLimit := by
  rw [image_words.1, image_words.2.1, image_words.2.2, gdt34.1, gdt34.2, gdtr.1]
  exact ⟨rfl, rfl, rfl⟩

/-- `iret_pilot` with descriptors (base 0x101070) and limit read from memory
satisfying `ImageGdt`. -/
theorem iret_mem {m : Nat → Nat} (h : ImageGdt m) (rip : Nat) (c : Sys.X86Trap.canonical rip) :
    iretCheck (fun i => m (gdtLo + 8*i)) (m 0x1010a8 % 2^16) 0 ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = true ∧
    iretOutcome ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = (3, 1, 0) := by
  obtain ⟨h3, h4, hl⟩ := h
  obtain ⟨i3, i4, il⟩ := image_gdt
  obtain ⟨p, o⟩ := iret_pilot rip c
  refine ⟨?_, o⟩
  have e3 : m (gdtLo + 8*3) = gdt 3 := h3.trans i3
  have e4 : m (gdtLo + 8*4) = gdt 4 := h4.trans i4
  have el : m 0x1010a8 % 2^16 = gdtLimit := by rw [hl]; exact il
  simp only [iretCheck, segOk, show (0x23 : Nat) / 8 = 4 from rfl,
    show (0x1b : Nat) / 8 = 3 from rfl, e3, e4, el] at p ⊢
  exact p

def apart (a : Nat) : Prop := a + 8 ≤ gdtLo ∨ gdtHi ≤ a

/-- Slot-indexed stores (`commit`, key `a / 8`) at apart addresses keep
`ImageGdt` of the word view `fun a => m (a / 8)`. -/
theorem stores_keep : ∀ (l : List (Nat × Nat)) (m : Nat → Nat), ImageGdt (fun a => m (a / 8)) →
    (∀ p ∈ l, apart p.1) → ImageGdt (fun a => ServicePilotStubScan.commit m l (a / 8))
  | [], _, h, _ => h
  | (a, v) :: r, m, h, ap => by
    have ha := ap (a, v) (by simp)
    simp only [apart, gdtLo, gdtHi] at ha
    apply stores_keep r _ _ (fun p hp => ap p (by simp [hp]))
    obtain ⟨h3, h4, hl⟩ := h
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Sys.X86Trap.upd] <;>
      (rw [ite_eq_right_iff.mpr (fun e => absurd e (by omega))]; assumption)

/-- The stub stores keep `ImageGdt`. -/
theorem stub_keeps (g : BootGate.Gate) {m : Nat → Nat} (h : ImageGdt (fun a => m (a / 8))) :
    ImageGdt (fun a => ServicePilotStubScan.commit m [(0x10cfd0, 0), (0x10cfc8, BootGate.vector g)] (a / 8)) :=
  stores_keep _ m h (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> (right; simp [gdtHi]))

/-- Staging writes (as address/value pairs with known address) keep `ImageGdt`. -/
theorem staging_keeps {o} (ho : o ∈ runAll stagingSlice 32 0 none []) {m : Nat → Nat}
    (h : ImageGdt (fun a => m (a / 8))) (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, ∃ w ∈ o.2.2, w.1 = some p.1) :
    ImageGdt (fun a => ServicePilotStubScan.commit m l (a / 8)) := by
  refine stores_keep l m h fun p hp => ?_
  obtain ⟨w, hw, e⟩ := hl p hp
  obtain ⟨a, ea, ap⟩ := staging_apart o ho w hw
  rw [ea] at e; cases e; exact ap

/-- The early handler path keeps `ImageGdt`. -/
theorem early_keeps {s : Backend.X64.XSt} (p : ServicePilotEarlyPath.Pre s) (h : ImageGdt s.m.mem) :
    ImageGdt (ServicePilotEarlyPath.runOps ServicePilotEarlyPath.path s).m.mem := by
  obtain ⟨f, -⟩ := ServicePilotEarlyPath.path_frame p
  obtain ⟨h3, h4, hl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [f _ (by decide)]; exact h3
  · rw [f _ (by decide)]; exact h4
  · rw [f _ (by decide)]; exact hl

/-- The `_start` TSS patch writes bytes 0x10109a..0x1010a0, all inside the word
at 0x101098 (TSS descriptor, low half). In word view that store keeps `ImageGdt`. -/
theorem tss_keeps {m : Nat → Nat} (h : ImageGdt m) (v : Nat) :
    ImageGdt (Sys.X86Trap.upd m 0x101098 v) := by
  obtain ⟨h3, h4, hl⟩ := h
  exact ⟨by simp [Sys.X86Trap.upd, h3], by simp [Sys.X86Trap.upd, h4], by simp [Sys.X86Trap.upd, hl]⟩

/-- Cold image instance. -/
theorem iret_cold (rip : Nat) (c : Sys.X86Trap.canonical rip) :
    iretCheck (fun i => byteImageMem pilot (gdtLo + 8*i)) (byteImageMem pilot 0x1010a8 % 2^16) 0
      ⟨rip, 0x23, 0x202, 0x205000, 0x1b⟩ = true :=
  (iret_mem ⟨rfl, rfl, rfl⟩ rip c).1

#print axioms swept_scan
#print axioms no_lgdt_swept
#print axioms staging_apart
#print axioms iret_mem
#print axioms stores_keep
#print axioms early_keeps
#print axioms iret_cold

end FormLang.Architecture.ServicePilotGdtStable
