import FormLang.Architecture.ServicePilotGdtStable

/-! GDT stability over every code byte of the pilot, extending
`ServicePilotGdtStable` (which swept only the IF=0 service ranges).

Scanned (file offset, end, VA), every byte offset, `decide +kernel` over `pilot`:
* `.text` 0x1000..0x1963 (VA 0x100000, `ServicePilotLoadedRun.layout`),
* `.controller` 0x18000..0x18dbf (VA 0x11d000),
* guest code 0x19000..0x191a2 (VA 0x200000).

`all_scan`: at every offset of these three sections there is no
`0F 01 /2` (LGDT, memory form) except at file 0x1012, and no 4-byte window
whose value, read as an absolute address or as a RIP-relative disp32 followed
by 0..4 immediate bytes, starts an access of up to 16 bytes overlapping
`gdtArea` = `[0x101070, 0x1010b0)`, except the windows at 0x1015, 0x1061,
0x106b, 0x1072, 0x10c5. The width 16 is stronger than `GdtStable.winHit`
(which tested only the start address). The exceptions are pinned
(`exceptions_pinned`) and are exactly:
* 0x1012 `LGDT [0x1010a8]` (32-bit mode, operand window 0x1015);
* 0x105d..0x1076 the TSS patch `MOV [0x10109a],AX; MOV [0x10109c],AL;
  MOV [0x10109f],AH` (windows 0x1061, 0x106b, 0x1072), kept by
  `GdtStable.tss_keeps`;
* 0x10c1 `LIDT [0x1010ae]` (window 0x10c5), a read of the IDTR pseudo-
  descriptor adjacent to the GDTR, no store.
So `_start`'s LGDT is the only LGDT in all code and no other absolute or
RIP-relative operand anywhere in the code (data tables in .text included)
touches the GDT (`lgdt_only`, `ref_only`).

Register-pointer stores outside `ServicePilotGdtStable`'s sweep, with targets:
* `_start` IDT writer 0x1125..0x113d (`MOV [RDI],AX`, `[RDI+2]`, `[RDI+4]`,
  `[RDI+6]`, `RDI += 16`), called with RDI = 0x102000 for 33 gates (loop of
  32 then one more) and RDI = 0x102800 for 2 gates (`idt_pinned`): targets
  `[0x102000, 0x102210)` and `[0x102800, 0x102820)`, apart (`idt_apart`).
* `.controller` entry 0x18004..0x1801e: `REP STOSQ` RDI = 0x107000 RCX = 0xc00
  and RDI = 0x111000 RCX = 0x16c0 (`ctrlhead_pinned`): `[0x107000, 0x10d000)`,
  `[0x111000, 0x11c600)`, apart (`ctrlhead_apart`).
* enter_guest REP MOVSQ/STOSQ and `[RDI+d]` (arenaA, frameA), form_reset
  `MOV [R14]` (arenaA, staging), end_service STOSQ (frameA), controller
  mailbox/staging for any `DeviceAt base`, supervisor stack pushes/locals
  (superStack): all regions of `ServicePilotStoreTargets`, above `gdtHi`
  (`regions_above`, `device_above`).
`region_keeps`: slot stores whose addresses all lie at or above `gdtHi` keep
`ImageGdt`; with the above every listed supervisor store keeps it.

Gaps (store target not proved from instruction semantics here): the IDT
writer's RDI and call count and the `.controller` head's RCX are read from the
pinned bytes, not executed; the stub/handler pushes and enter_guest's
`PUSH` saves rely on RSP being in `superStack` or `frameA` (from the sweeps'
premises, not reproved); the guest code's stores (0x19030.. pushes and any
user store) are user-mode and rely on paging (`ServicePilotRestore.protected_region`),
not on this scan. .text 0x1724..0x1963 is data (dispatch tables, strings),
scanned but not executed.

Timing: `sec0`/`sec1` take about 6 s and 11 s. This is an exhaustive scan of
every byte offset of the real image (5.9 KiB), which is the claim itself, so
computation is appropriate. -/
namespace FormLang.Architecture.ServicePilotGdtAll
open ServicePilotIretFields (bytesAt)
open ServicePilotGdtStable
open ServicePilotWitnessElf (pilot pilotView)

/-! ### Whole-code scan with exceptions -/

/-- Absolute or RIP-relative (0..4 trailing immediate bytes) window at VA `va`
with value `v` starts an access of up to 16 bytes overlapping the area. -/
def refHit (va v : Nat) : Bool :=
  (v < gdtHi && gdtLo < v + 16) ||
    (let d := (va + 4 + v) % 2^32; d < gdtHi && gdtLo < d + 20)

def noLgdtEx (ex : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | o, l@(_ :: r) => (ex.contains o || !lgdtAt l) && noLgdtEx ex (o + 1) r

def noRefEx (ex : List Nat) : Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | o, va, l@(_ :: r) =>
    (ex.contains o || r.length < 3 || !refHit va (w4 l)) && noRefEx ex (o + 1) (va + 1) r

def lgdtEx : List Nat := [0x1012]
def refEx : List Nat := [0x1015, 0x1061, 0x106b, 0x1072, 0x10c5]

/-- `(file start, file end, VA of file start)`: .text, .controller, guest. -/
def sections : List (Nat × Nat × Nat) :=
  [(0x1000, 0x1963, 0x100000), (0x18000, 0x18dbf, 0x11d000), (0x19000, 0x191a2, 0x200000)]

def secOk (r : Nat × Nat × Nat) : Bool :=
  noLgdtEx lgdtEx r.1 (bytesAt r.1 r.2.1) && noRefEx refEx r.1 r.2.2 (bytesAt r.1 r.2.1)

private theorem sec0 : secOk (0x1000, 0x1963, 0x100000) = true := by
  simp only [secOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem sec1 : secOk (0x18000, 0x18dbf, 0x11d000) = true := by
  simp only [secOk, bytesAt, pilotView.extract]
  decide +kernel
private theorem sec2 : secOk (0x19000, 0x191a2, 0x200000) = true := by
  simp only [secOk, bytesAt, pilotView.extract]
  decide +kernel

theorem all_scan : sections.all secOk = true := by
  simp only [sections, List.all_cons, List.all_nil, sec0, sec1, sec2, Bool.and_self]

theorem noLgdtEx_drop (ex : List Nat) : ∀ (o : Nat) (l : List Nat), noLgdtEx ex o l = true →
    ∀ i, lgdtAt (l.drop i) = true → o + i ∈ ex
  | _, [], _, i, h => by simp [lgdtAt] at h
  | o, x :: r, h, i, hi => by
    simp only [noLgdtEx, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases i with
    | zero =>
      rcases h.1 with c | c
      · simpa using c
      · simp [c] at hi
    | succ i =>
      have := noLgdtEx_drop ex (o + 1) r h.2 i hi
      rwa [Nat.add_right_comm, Nat.add_assoc] at this

theorem noRefEx_drop (ex : List Nat) : ∀ (o va : Nat) (l : List Nat), noRefEx ex o va l = true →
    ∀ i, 4 ≤ (l.drop i).length → refHit (va + i) (w4 (l.drop i)) = true → o + i ∈ ex
  | _, _, [], _, i, hl, _ => by simp at hl
  | o, va, x :: r, h, i, hl, hi => by
    simp only [noRefEx, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    cases i with
    | zero =>
      rcases h.1 with (c | c) | c
      · simpa using c
      · simp at hl; omega
      · simp at hi; simp [hi] at c
    | succ i =>
      have := noRefEx_drop ex (o + 1) (va + 1) r h.2 i (by simpa using hl)
        (by rw [show va + 1 + i = va + (i + 1) by omega]; simpa using hi)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- The only LGDT in .text, .controller and guest code is at file 0x1012. -/
theorem lgdt_only : ∀ r ∈ sections, ∀ i,
    lgdtAt ((bytesAt r.1 r.2.1).drop i) = true → r.1 + i = 0x1012 := by
  intro r hr i h
  have s := List.all_eq_true.mp all_scan r hr
  simp only [secOk, Bool.and_eq_true] at s
  simpa [lgdtEx] using noLgdtEx_drop _ _ _ s.1 i h

/-- The only operand windows reaching the GDT area are the five exceptions. -/
theorem ref_only : ∀ r ∈ sections, ∀ i, 4 ≤ ((bytesAt r.1 r.2.1).drop i).length →
    refHit (r.2.2 + i) (w4 ((bytesAt r.1 r.2.1).drop i)) = true → r.1 + i ∈ refEx := by
  intro r hr i hl h
  have s := List.all_eq_true.mp all_scan r hr
  simp only [secOk, Bool.and_eq_true] at s
  exact noRefEx_drop _ _ _ _ s.2 i hl h

/-! ### Pinned exceptions and register-store sites -/

def pin (o : Nat) (l : List Nat) : Bool := bytesAt o (o + l.length) == l

/-- LGDT [0x1010a8]; TSS patch; LIDT [0x1010ae]. -/
def exceptionPins : List (Nat × List Nat) :=
  [(0x1012, [0x0f,0x01,0x15,0xa8,0x10,0x10,0x00]),
   (0x105d, [0x66,0x89,0x04,0x25,0x9a,0x10,0x10,0x00,0xc1,0xe8,0x10,0x88,0x04,0x25,0x9c,0x10,
     0x10,0x00,0x88,0x24,0x25,0x9f,0x10,0x10,0x00]),
   (0x10c1, [0x0f,0x01,0x1c,0x25,0xae,0x10,0x10,0x00])]

theorem exceptions_pinned : exceptionPins.all (fun p => pin p.1 p.2) = true := by
  simp only [exceptionPins, pin, bytesAt, pilotView.extract]
  decide +kernel

/-- IDT setup: `MOV EDI,0x102000; MOV ESI,0x100740; MOV ECX,32; LODSD;
MOV EDX,0x8e00; CALL 0x1125; LOOP; MOV EAX,0x100223; CALL 0x1125;
MOV EDI,0x102800; ...; CALL 0x1125; ...; CALL 0x1125`, and the writer
0x1125: `MOV [RDI],AX; MOV WORD [RDI+2],8; MOV [RDI+4],DX; SHR EAX,16;
MOV [RDI+6],AX; ADD RDI,16; RET`. -/
def idtPins : List (Nat × List Nat) :=
  [(0x107d, [0xbf,0x00,0x20,0x10,0x00,0xbe,0x40,0x07,0x10,0x00,0xb9,0x20,0x00,0x00,0x00,0xad,
     0xba,0x00,0x8e,0x00,0x00,0xe8,0x8e,0x00,0x00,0x00,0xe2,0xf3,0xb8,0x23,0x02,0x10,0x00,0xe8,
     0x82,0x00,0x00,0x00,0xbf,0x00,0x28,0x10,0x00,0xb8,0x29,0x02,0x10,0x00,0xba,0x00,0xee,0x00,
     0x00,0xe8,0x6e,0x00,0x00,0x00,0xb8,0x32,0x02,0x10,0x00,0xe8,0x64,0x00,0x00,0x00]),
   (0x1125, [0x66,0x89,0x07,0x66,0xc7,0x47,0x02,0x08,0x00,0x66,0x89,0x57,0x04,0xc1,0xe8,0x10,
     0x66,0x89,0x47,0x06,0x48,0x83,0xc7,0x10,0xc3])]

theorem idt_pinned : idtPins.all (fun p => pin p.1 p.2) = true := by
  simp only [idtPins, pin, bytesAt, pilotView.extract]
  decide +kernel

/-- Gate `i` of the writer at base `b` stores bytes `[b+16i, b+16i+8)`. -/
theorem idt_apart : ∀ i, i < 33 → gdtHi ≤ 0x102000 + 16*i ∧ 0x102000 + 16*i + 8 ≤ 0x102210 ∧
    (i < 2 → gdtHi ≤ 0x102800 + 16*i ∧ 0x102800 + 16*i + 8 ≤ 0x102820) := by
  intro i h; simp only [gdtHi]; omega

/-- .controller entry: `MOV EDI,0x107000; MOV ECX,0xc00; REP STOSQ;
MOV EDI,0x111000; MOV ECX,0x16c0; REP STOSQ`. -/
def ctrlHeadPin : List Nat :=
  [0xbf,0x00,0x70,0x10,0x00,0xb9,0x00,0x0c,0x00,0x00,0xf3,0x48,0xab,0xbf,0x00,0x10,0x11,0x00,
   0xb9,0xc0,0x16,0x00,0x00,0xf3,0x48,0xab]

theorem ctrlhead_pinned : pin 0x18004 ctrlHeadPin = true := by
  simp only [pin, ctrlHeadPin, bytesAt, pilotView.extract]
  decide +kernel

theorem ctrlhead_apart : gdtHi ≤ 0x107000 ∧ 0x107000 + 8*0xc00 = 0x10d000 ∧
    gdtHi ≤ 0x111000 ∧ 0x111000 + 8*0x16c0 = 0x11c600 := by decide

open ServicePilotStoreTargets in
theorem regions_above :
    [savedSP, superStack, arenaA, frameA].all (fun r => gdtHi ≤ r.1) = true := by decide

open ServicePilotStoreTargets in
theorem device_above {base : Nat} (h : ServicePilotFrame.DeviceAt base) :
    gdtHi ≤ (mailbox base).1 ∧ gdtHi ≤ (staging base).1 := by
  obtain ⟨lo, _, _⟩ := h; simp only [mailbox, staging, gdtHi]; omega

/-- Slot stores at addresses all `≥ gdtHi` keep `ImageGdt`. -/
theorem region_keeps (l : List (Nat × Nat)) {m : Nat → Nat} (h : ImageGdt (fun a => m (a / 8)))
    (hl : ∀ p ∈ l, gdtHi ≤ p.1) :
    ImageGdt (fun a => ServicePilotStubScan.commit m l (a / 8)) :=
  stores_keep l m h fun p hp => Or.inr (hl p hp)

#print axioms all_scan
#print axioms lgdt_only
#print axioms ref_only
#print axioms exceptions_pinned
#print axioms idt_pinned
#print axioms ctrlhead_pinned
#print axioms device_above
#print axioms region_keeps

end FormLang.Architecture.ServicePilotGdtAll
