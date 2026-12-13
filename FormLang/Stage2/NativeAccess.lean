import FormLang.Stage2.NativeReboot

/-! Lift the executable self-run guard to the installed Sv39 layout.
This covers Form data operations, not fetch, implicit page walks, or the
machine-mode monitor's deliberate UART accesses. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64 NativeMapping

def RamWord (a : Nat) : Prop :=
  DATA_PA ≤ wordPA a ∧ wordPA a + 8 ≤ RAM + 0x10000000 ∧ wordPA a % 8 = 0 ∧
    ∀ d < 8, translate (GP_VA + (a*8 + d)) = some (wordPA a + d)

theorem ram_word {a} (h : Mapped a) : RamWord a :=
  ⟨(wordPA_bounds h).1,(wordPA_bounds h).2,wordPA_aligned a,fun _ hd => translate_byte h hd⟩

def RamAccess : Instr → MSt → Prop
  | .basic (.ld _ a), s | .basic (.st a _), s => RamWord (s.regs a)
  | .basic (.ldw ..), _ | .basic (.stw ..), _ => False
  | _, _ => True

private theorem ram_of_guard {i s} (safe : Safe Resource.memoryEnd i s) (g : ramGuard i s = true) :
    RamAccess i s := by
  cases i with
  | basic b =>
    cases b <;> simp only [ramGuard, decide_eq_true_eq, RamAccess, Safe] at safe g ⊢
      <;> first | trivial | contradiction | exact ram_word ⟨safe,g⟩
  | _ => trivial

/-- Every reached data access resolves to eight consecutive RAM bytes, not
just an address below the end of the virtual window. -/
theorem cold_access {fuel} (h : checkMapped fuel = true) :
    ∀ {q u c i}, Steps seedCode 0 (initialForm selfText) q u c → fetch seedCode q = some i →
      Safe Resource.memoryEnd i u ∧ RamAccess i u := by
  obtain ⟨cold,addresses⟩ := mapped_sound h
  intro q u c i run read
  have safe := checkCold_sound cold run read
  exact ⟨safe,ram_of_guard safe (addresses run read)⟩

/-- Host-side loader and dump addresses in `native-build.py`. -/
theorem transport_address {a : Nat} (lo : Front.TXT ≤ a) (hi : a < Resource.memoryEnd) :
    RamWord a ∧ wordPA a = 0x82000000 + a*8 := by
  unfold Front.TXT at lo
  refine ⟨ram_word ⟨hi,.inr (by omega)⟩,?_⟩
  rw [wordPA,ite_eq_right (by omega)]; rfl

/-- Kernel controls: a window-only checker would allow both UART endpoints. -/
example : ramGuard (.basic (.ld 1 2)) ⟨fun _ => 0x1000, fun _ => 0⟩ = false ∧
    ramGuard (.basic (.st 2 1)) ⟨fun _ => 0x11ff, fun _ => 0⟩ = false ∧
    ramGuard (.basic (.ld 1 2)) ⟨fun _ => 0x1200, fun _ => 0⟩ = true := by decide

end FormLang.Stage2.NativeBootstrap
