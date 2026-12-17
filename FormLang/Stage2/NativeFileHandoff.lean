import FormLang.Stage2.NativeSelfHosting
import FormLang.Stage2.NativePhysical
import FormLang.Stage2.NativeFileProtocol

/-! Extraction from physical RAM after the modeled monitor dispatch. A
corresponding stopped snapshot is an explicit interface, not a theorem about
QEMU. All byte and word bounds needed by the publication protocol follow. -/
namespace FormLang.Stage2.NativeBootstrap
open Backend.Rv64 NativePhysical NativeMapping NativePublication

private theorem read_bound (m : NativePhysical.Bytes) (p n : Nat) : readLE m p n < 256^n := by
  induction n generalizing p with
  | zero => simp [readLE]
  | succ n ih =>
    rw [readLE,Nat.pow_succ]
    have := ih (p+1)
    have := (m p).toNat_lt
    omega

def ramCells (m : NativePhysical.Bytes) (a : Nat) := readLE m (wordPA a) 8

theorem ramCells_unsigned (m : NativePhysical.Bytes) : NativeFileProtocol.Unsigned (ramCells m) :=
  ⟨read_bound m _ 8,read_bound m _ 8,fun _ _ => read_bound m _ 8⟩

private theorem transfer {m v} (ram : Corresponds m v)
    (valid : elfOK (targetMemory GP_VA v)) (size prior data r) :
    finish (ramCells m) size prior data r = finish (targetMemory GP_VA v) size prior data r := by
  have form : ramCells m LENW = targetMemory GP_VA v LENW := ram _ (by unfold Mapped; decide)
  have stop : ramCells m (NativeElf.base-1) = targetMemory GP_VA v (NativeElf.base-1) :=
    ram _ (by unfold Mapped; decide)
  have same : words (ramCells m) = words (targetMemory GP_VA v) := by
    unfold words count; rw [stop]; apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi
    have cap := valid.2
    have top : NativeElf.payload + NativeElf.maxWords < 0x1000000 := by decide
    have lo : 0x1200 ≤ NativeElf.base := by decide
    apply ram; unfold Mapped; constructor <;> omega
  simp only [finish,formOK,elfOK,same,count,form,stop]

/-- Invert the abstract publication contract using a perfect stage. This is
not an assumption that staging succeeded. It recovers all the guards and
identifies the exact byte string before performing any host I/O. -/
theorem Commit.valid {m size file} (h : Commit m size file) :
    formOK m size ∧ elfOK m ∧ narrowOK m ∧ output m = file := by
  have probe := h none (some file) true
  rw [finish_exact, ite_eq_left (show some file = some file ∧ true = true from ⟨rfl,rfl⟩)] at probe
  split at probe
  · rename_i guards
    exact ⟨guards.1, guards.2.1, guards.2.2.1, (Option.some.inj guards.2.2.2.1).symm⟩
  · cases probe

/-- The compiler need not have been run on itself. All cursor and code
cells are mapped, independently of the content of the application. -/
theorem Commit.ram {u size file m} (h : Commit (targetMemory GP_VA u) size file)
    (rel : Corresponds m u) : Commit (ramCells m) size file := by
  intro prior data r
  rw [transfer rel h.valid.2.1, h]

/-- A failed native pass need only clear the ELF cursor. The decoder
cannot recover a stale candidate, even if the Form cursor is current. -/
theorem extract_cleared {m : NativePhysical.Bytes} (zero : ramCells m (NativeElf.base-1) = 0)
    (size : Nat) : NativeFileProtocol.extract (ramCells m) size = none := by
  rw [NativeFileProtocol.extract_refines (ramCells_unsigned m),ite_eq_right]
  rintro ⟨_,lo,_⟩
  rw [zero] at lo
  exact Nat.not_lt_zero _ lo

theorem Commit.extract {m size file} (h : Commit (ramCells m) size file) :
    NativeFileProtocol.extract (ramCells m) size = some file := by
  obtain ⟨form, elf, narrow, out⟩ := h.valid
  rw [NativeFileProtocol.extract_refines (ramCells_unsigned m), ite_eq_left ⟨form,elf⟩]
  exact (Artifact.packElf_exact _ _).mpr ⟨narrow, out.symm⟩

/-- The descriptor-based adapter checks the actual length of the bytes
extracted from RAM, not a length supplied by the caller. -/
theorem Commit.file {m size file} (h : Commit (ramCells m) size file)
    (prior : Option Artifact.Bytes) (transport : Bool) (obs : Option NativeFileProtocol.Stage)
    (r : Bool) :
    NativeFileProtocol.run (ramCells m) size prior transport obs r =
      if transport ∧ NativeFileProtocol.stage obs file.length = some file ∧ r then
        (true,some file) else (false,prior) := by
  have len : 4 * count (ramCells m) = file.length := by
    rw [← output_length, h.valid.2.2.2]
  rw [NativeFileProtocol.run_refines (ramCells_unsigned m), h, len]
  cases transport <;> simp

/-- Once the stopped RAM matches the machine state, the only remaining
conditions are transport, descriptor checks, exact readback and rename. -/
theorem machine_file {file counter u} (run : MachineRun file counter u)
    {m : NativePhysical.Bytes} (ram : Corresponds m u)
    (prior : Option Artifact.Bytes) (transport : Bool) (obs : Option NativeFileProtocol.Stage)
    (r : Bool) :
    NativeFileProtocol.run (ramCells m) selfText.length prior transport obs r =
      if transport ∧ NativeFileProtocol.stage obs file.length = some file ∧ r then
        (true,some file) else (false,prior) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,commit⟩ := run
  exact (commit.ram ram).file prior transport obs r

end FormLang.Stage2.NativeBootstrap
