import FormLang.Stage2.NativeFixedPoint

/-! The `--kind elf` exit path in `scripts/native-build.py`.

Assumptions: the guest is stopped, `m` gives the exact unsigned little-endian
64-bit cells returned by the loader at GP + 8*i, and the private artifact
passed to `native-artifact.py` contains exactly the packed bytes. Errors before
staging abort without touching the destination. As in `Artifact.publish`, the
stage is fresh in a trusted directory, `none` models a failed stage, `some`
is its readback, and the single rename is atomic with no concurrent writers.
This models neither power loss nor the implementation of Python, QEMU or POSIX. -/
namespace FormLang.Stage2.NativePublication
open Isa SelfHost Front Backend.Rv64 NativeBootstrap
open Artifact (Bytes)

/-- The Form cursor is checked even when requesting an ELF. -/
abbrev formOK (m : Nat → Nat) (size : Nat) :=
  OUT ≤ m LENW ∧ m LENW ≤ OUT + 4 * size ∧ (m LENW - OUT) % 4 = 0

abbrev elfOK (m : Nat → Nat) :=
  NativeElf.payload < m (NativeElf.base-1) ∧
  m (NativeElf.base-1) ≤ NativeElf.payload + NativeElf.maxWords

def count (m : Nat → Nat) := m (NativeElf.base-1) - NativeElf.base

def words (m : Nat → Nat) := (List.range (count m)).map fun i => m (NativeElf.base+i)

/-- Includes the shell, not just the lowered instructions. -/
abbrev narrowOK (m : Nat → Nat) := ∀ w ∈ words m, w < 2^32

/-- Neither an invalid cursor nor a failed uint32 pack reaches rename. -/
def finish (m : Nat → Nat) (size : Nat) (prior stage : Option Bytes) (renameOK : Bool) :=
  if formOK m size ∧ elfOK m then
    Artifact.publish prior (Artifact.packElf (words m)) stage (4 * count m) renameOK
  else (false, prior)

theorem preserve (m : Nat → Nat) (size : Nat) (prior stage : Option Bytes) (r : Bool) :
    (finish m size prior stage r).1 = false → (finish m size prior stage r).2 = prior := by
  unfold finish
  split
  · exact Artifact.preserve _ _ _ _ _
  · exact fun _ => rfl

private theorem packed_length (ws : List Nat) : (words32 ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold words32 at *
    rw [List.flatMap_cons, List.length_append, ih]
    simp [le, Nat.mul_succ, Nat.add_comm]

theorem output_length (m : Nat → Nat) : (output m).length = 4 * count m := by
  change (words32 (words m)).length = _
  rw [packed_length, words, List.length_map, List.length_range]

private theorem commit (prior stage : Option Bytes) (bs : Bytes) (r : Bool) :
    Artifact.publish prior (some bs) stage bs.length r =
      if stage = some bs ∧ r then (true, some bs) else (false, prior) := by
  cases stage with
  | none => simp [Artifact.publish]
  | some tmp =>
    by_cases h : tmp = bs
    · subst tmp; cases r <;> simp [Artifact.publish]
    · simp [Artifact.publish, h]

/-- Complete success and failure specification for arbitrary guest memory.
The byte equality alone would not exclude silent truncation of a high cell. -/
theorem finish_exact (m : Nat → Nat) (size : Nat) (prior stage : Option Bytes) (r : Bool) :
    finish m size prior stage r =
      if formOK m size ∧ elfOK m ∧ narrowOK m ∧ stage = some (output m) ∧ r then
        (true, some (output m)) else (false, prior) := by
  unfold finish
  by_cases cursors : formOK m size ∧ elfOK m
  · rw [ite_eq_left cursors]
    by_cases fits : narrowOK m
    · have pack : Artifact.packElf (words m) = some (output m) :=
        (Artifact.packElf_exact _ _).mpr ⟨fits, rfl⟩
      rw [pack, ← output_length, commit]
      split
      · rename_i h; rw [ite_eq_left ⟨cursors.1,cursors.2,fits,h⟩]
      · rename_i h; rw [ite_eq_right (fun g => h g.2.2.2)]
    · have pack : Artifact.packElf (words m) = none := by
        cases h : Artifact.packElf (words m) with
        | none => rfl
        | some bs => exact (fits ((Artifact.packElf_exact _ _).mp h).1).elim
      rw [pack, ite_eq_right (fun h => fits h.2.2.1)]
      rfl
  · rw [ite_eq_right cursors, ite_eq_right (fun h => cursors ⟨h.1,h.2.1⟩)]

/-- Reusable when the compiler also supplies the Form cursor and cell bounds. -/
theorem finish_image {m : Nat → Nat} {size : Nat} {bs : Bytes}
    (form : formOK m size) (elf : elfOK m) (fits : narrowOK m) (bytes : output m = bs)
    (prior stage : Option Bytes) (r : Bool) :
    finish m size prior stage r =
      if stage = some bs ∧ r then (true, some bs) else (false, prior) := by
  rw [finish_exact, bytes]
  split
  · rename_i h; rw [ite_eq_left h.2.2.2]
  · rename_i h; rw [ite_eq_right (fun g => h ⟨form,elf,fits,g⟩)]

/-- Every successful commit from the self-hosted RV64 run is the complete
bootable image of the executing program. Neither cursor validation nor
checked narrowing is replaced by a comparison with a reference file. -/
theorem reproduce_publication {s gp N t} (input : At s.mem TXT (selfText ++ [0]))
    (safe : ReachableSafe seedCode N 0 s) (init : Rel gp N s t) (room : Resource.memoryEnd ≤ N) :
    ∃ P n v, lowerA seedCode = .ok P ∧ P.length = 5555 ∧
      Reloc.words seedCode = .ok (P.map RInstr.encode) ∧
      RSteps P 0 t 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      targetMemory gp v (NativeElf.base-1) = NativeElf.base + 10675 ∧
      output (targetMemory gp v) = (compilerImage P).data.toList ∧
      ∀ prior stage r,
        let m := targetMemory gp v
        let bs := (compilerImage P).data.toList
        finish m selfText.length prior stage r =
          if formOK m selfText.length ∧ narrowOK m ∧ stage = some bs ∧ r then
            (true, some bs) else (false, prior) := by
  obtain ⟨P,n,v,ok,len,words,run,halt,stop,bytes⟩ := reproduce input safe init room
  refine ⟨P,n,v,ok,len,words,run,halt,stop,bytes,?_⟩
  have valid : elfOK (targetMemory gp v) := by unfold elfOK; rw [stop]; decide
  intro prior stage r
  dsimp only
  rw [finish_exact, bytes]
  split
  · rename_i h; rw [ite_eq_left ⟨h.1,h.2.2⟩]
  · rename_i h; rw [ite_eq_right (fun g => h ⟨g.1,valid,g.2⟩)]

end FormLang.Stage2.NativePublication
