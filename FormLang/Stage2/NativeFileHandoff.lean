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

private theorem unsigned (m : NativePhysical.Bytes) : NativeFileProtocol.Unsigned (ramCells m) :=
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

/-- Once the stopped RAM matches the machine state, the only remaining
conditions are transport, descriptor checks, exact readback and rename. -/
theorem machine_file {file counter u} (run : MachineRun file counter u)
    {m : NativePhysical.Bytes} (ram : Corresponds m u)
    (prior : Option Artifact.Bytes) (transport : Bool) (obs : Option NativeFileProtocol.Stage)
    (r : Bool) :
    NativeFileProtocol.run (ramCells m) selfText.length prior transport obs r =
      if transport ∧ NativeFileProtocol.stage obs file.length = some file ∧ r then
        (true,some file) else (false,prior) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out,commit⟩ := run
  have valid : elfOK (targetMemory GP_VA u) := by
    have success := commit none (some file) true
    rw [finish,ite_eq_left (by exact ⟨rfl,rfl⟩ : some file = some file ∧ true = true)] at success
    split at success
    · rename_i h; exact h.2
    · cases success
  have len : 4 * count (ramCells m) = file.length := by
    rw [← output_length,← out]
    exact congrArg List.length (physical_output ram (Nat.le_trans valid.2 (by decide)))
  rw [NativeFileProtocol.run_refines (unsigned m),transfer ram valid,commit,len]
  cases transport <;> simp

end FormLang.Stage2.NativeBootstrap
