import FormLang.Stage2.NativeApplication

/-! Physical RAM at the transition from the translated payload to the direct
M-mode monitor. The file contributes its actual PT_LOAD bytes. No value of
`RSt.mem` from the payload is interpreted as a byte, even in unused RAM. -/
namespace FormLang.Stage2.NativeTrapRun
open Backend.Rv64 NativeBootstrap NativePhysical

/-- The monitor addresses physical bytes, not GP-relative doublewords. -/
def view (m : Bytes) (a : Nat) := (m a).toNat

def enter (v : RSt) (m : Bytes) : RSt := { v with mem := view m }

/-- Only the 32-byte decimal scratch area can change during a report. -/
def Frame (before after : Bytes) : Prop :=
  ∀ a, a < DIGITS ∨ DIGITS + 32 ≤ a → after a = before a

/-- Validate that the generic `plain` rule cannot hide an LD or SD in the
shipped handler. Its only memory effects use the special byte and MMIO rules. -/
private def registerOnly (w : Nat) : Bool :=
  match NativeDecode.decode w with
  | some (.ld ..) | some (.sd ..) => false
  | _ => true

private theorem handler_checked : handler.all registerOnly = true := by
  rw [NativeMonitor.handler_layout]
  decide +kernel

private theorem plain_mem {p w : Nat} {i} (fetch : handler[p]? = some w)
    (dec : NativeDecode.decode w = some i) (s : RSt) : (exec1 i s).mem = s.mem := by
  have checked := List.all_eq_true.mp handler_checked w (List.mem_of_getElem? fetch)
  unfold registerOnly at checked
  rw [dec] at checked
  cases i <;> first | contradiction | simp only [exec1, set_mem]

/-- Byte RAM is closed under each intermediate step, including repetitions
of the decimal extraction loop. This works for *any* `Run`, not just the
particular witnesses in `NativeReport.success`. -/
theorem report_frame {p s q t events b} (run : NativeReport.Run p s q t events)
    (init : s.mem = view b) : ∃ c, t.mem = view c ∧ Frame b c := by
  induction run generalizing b with
  | refl | finish => exact ⟨b, init, fun _ _ => rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨m, eq, first⟩ := ih₁ init
    obtain ⟨c, final, last⟩ := ih₂ eq
    exact ⟨c, final, fun a h => (last a h).trans (first a h)⟩
  | plain fetch dec _ _ ih => exact ih ((plain_mem fetch dec _).trans init)
  | rem _ _ _ ih | div _ _ _ ih | load _ _ _ _ ih => exact ih ((set_mem ..).trans init)
  | uart _ _ _ _ ih | branch _ _ _ _ _ _ ih => exact ih init
  | @store _ s _ _ _ _ lo hi _ ih =>
    let m : Bytes := fun a => if a = s.rd 13 then UInt8.ofNat (s.rd 15) else b a
    have eq : Isa.upd s.mem (s.rd 13) (s.rd 15 % 256) = view m := by
      funext a
      simp only [Isa.upd, init, view, m]
      split <;> simp only [UInt8.toNat_ofNat']
    obtain ⟨c, final, frame⟩ := ih eq
    refine ⟨c, final, fun a outside => (frame a outside).trans ?_⟩
    exact ite_eq_right (by omega)

/-- The MMIO widths, test alignment and span of scratch are facts about the
actual RV64 layout. The data window begins strictly above the entire scratch. -/
theorem addresses : TEST_PA % 4 = 0 ∧ TEST_PA + 4 ≤ UART_PA ∧ UART_PA + 1 ≤ RAM ∧
    RAM + 4*(boot (RAM + 0x800)).length ≤ RAM + 0x800 ∧
    RAM + 0x800 + 4*handler.length ≤ ROOT ∧ ROOT + 0x3000 = PAYLOAD ∧
    PAYLOAD + 0xec000 = DIGITS ∧ DIGITS + 32 ≤ DATA_PA ∧
    DATA_PA < RAM + 0x10000000 ∧ RAM + 0x10000000 ≤ W := by
  rw [NativeMonitor.handler_layout]
  decide +kernel

/-- Byte-for-byte placement at RAM, including the boot stub, handler, actual
page tables and the payload. `NativeLoader.load` checks the only admitted
ELF prefix. The memory outside the segment is supplied by the caller. -/
def place (file : Artifact.Bytes) (m : Bytes) : Bytes := fun a =>
  if RAM ≤ a then (file.drop 4096)[a-RAM]?.getD (m a) else m a

def Fits (file : Artifact.Bytes) : Prop := RAM + (file.drop 4096).length ≤ DIGITS

def Resident (file : Artifact.Bytes) (m : Bytes) : Prop :=
  ∀ i x, (file.drop 4096)[i]? = some x → m (RAM+i) = x

theorem placed (file : Artifact.Bytes) (m : Bytes) : Resident file (place file m) := by
  intro i x h
  simp only [place, ite_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left, h, Option.getD_some]

theorem place_outside {file m a} (fit : Fits file) (out : a < RAM ∨ DIGITS ≤ a) :
    place file m a = m a := by
  unfold place
  split
  · unfold Fits at fit
    rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl

theorem Resident.payload {file P pc s m q v b n} (image : Resident file m) (fit : Fits file)
    (path : RamRun P pc s m q v b n) : Resident file b := by
  intro i x h
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  unfold Fits at fit
  have : DIGITS + 32 ≤ DATA_PA := by decide
  exact (path.frame (.inl (by omega))).trans (image i x h)

theorem Resident.report {file b c} (image : Resident file b) (fit : Fits file)
    (frame : Frame b c) : Resident file c := by
  intro i x h
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  unfold Fits at fit
  exact (frame _ (.inl (by omega))).trans (image i x h)

private theorem read_same {b c : Bytes} (same : ∀ a, DATA_PA ≤ a → c a = b a)
    {p : Nat} (lo : DATA_PA ≤ p) (n : Nat) : readLE c p n = readLE b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [readLE, readLE, same _ lo, ih (by omega)]

theorem Frame.data {b c} (frame : Frame b c) (a : Nat) :
    readLE c (wordPA a) 8 = readLE b (wordPA a) 8 := by
  apply read_same (fun _ lo => frame _ (.inr (Nat.le_trans (by decide) lo)))
  unfold wordPA DATA_PA BIG_PA RAM
  split <;> omega

theorem Frame.corresponds {b c v} (frame : Frame b c) (h : Corresponds b v) : Corresponds c v :=
  fun a ha => (frame.data a).trans (h a ha)

theorem Frame.observes {b c u v} (frame : Frame b c) (h : Observes u v b) : Observes u v c :=
  ⟨h.1, fun a ha => (frame.data a).trans (h.2 a ha)⟩

theorem place_corresponds {file m v} (fit : Fits file) (init : Corresponds m v) :
    Corresponds (place file m) v := by
  intro a ha
  rw [read_same (b := m) (fun _ lo => place_outside fit (.inr (Nat.le_trans (by decide) lo)))
    (NativeMapping.wordPA_bounds ha).1]
  exact init a ha

end FormLang.Stage2.NativeTrapRun
