import FormLang.Stage2.NativeCommit
import FormLang.Stage2.NativeDecode
import FormLang.Stage2.NativeSafeRun

/-! Reboot the published ELF at the payload boundary. Only the bytes are
passed to the second model. The `RSteps` witness uses the decoded instruction
list, including sign-normalized LUI fields. The machine monitor itself is
outside the modeled transition from loading to payload entry. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64 NativeDecode NativePublication

def decodePayload (bytes : List UInt8) : Option (List RInstr) := do
  let words ← payloadWords bytes
  words.mapM decode

private theorem decode_all (P : List RInstr)
    (ok : ∀ i ∈ P, decode i.encode = some (canonical i)) :
    (P.map RInstr.encode).mapM decode = some (P.map canonical) := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    simp [List.mapM_cons,ok.1,ih ok.2]

theorem decode_image {C P} (ok : lowerA C = .ok P) (size : P.length * 4 ≤ 0xec000) :
    decodePayload (compilerImage P).data.toList = some (P.map canonical) := by
  unfold decodePayload
  rw [reload ok size]
  exact decode_all P (lowerA_decode ok)

private theorem fetch_map {P pc i} (h : fetchR P pc = some i) :
    fetchR (P.map canonical) pc = some (canonical i) := by
  unfold fetchR at *
  split at h
  · rename_i hp; simp [hp,h]
  · contradiction

theorem fetch_map_ecall {P pc} (h : fetchR P pc = some .ecall) :
    fetchR (P.map canonical) pc = some .ecall := fetch_map h

theorem decoded_steps {P a s b t n} (run : RSteps P a s b t n) :
    RSteps (P.map canonical) a s b t n := by
  induction run with
  | refl => exact .refl
  | step hf hn _ ih =>
    apply RSteps.step (fetch_map hf) (by rw [next_canonical]; exact hn)
    rw [exec_canonical]; exact ih

/-- A generation consumes ELF bytes, runs the decoded payload from fresh
source memory, and produces exactly the same bytes. At the modeled file
boundary successful staging and rename suffice, and failure preserves prior. -/
def Generation (file : Artifact.Bytes) : Prop :=
  ∃ P v n, decodePayload file = some P ∧
    RSteps P 0 (initialTarget selfText) 5554 v n ∧ fetchR P 5554 = some .ecall ∧
    output (targetMemory GP_VA v) = file ∧ Commit (targetMemory GP_VA v) selfText.length file

theorem reboot_of_safe (safe : ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText)) :
    ∃ img, image seedCode = .ok img ∧ Generation (elf img).data.toList := by
  obtain ⟨P,n,v,ok,len,run,halt,out,commit⟩ := cold_commit safe
  have hw : Reloc.words seedCode = .ok (P.map RInstr.encode) := by
    obtain ⟨Q,h,_,words⟩ := seed_lowered
    rw [ok] at h; cases h; exact words
  have eq := NativeElf.image_eq _ _ hw (by rw [List.length_map,len]; decide)
  exact ⟨_,eq,P.map canonical,v,n,decode_image ok (by rw [len]; decide),
    decoded_steps run,fetch_map halt,out,commit⟩

theorem reboot {fuel : Nat} (checked : checkCold fuel = true) :
    ∃ img, image seedCode = .ok img ∧ Generation (elf img).data.toList :=
  reboot_of_safe (checkCold_sound checked)

/-- The second loader sees the first execution's extracted bytes. -/
theorem boot_twice {fuel : Nat} (checked : checkCold fuel = true) :
    ∃ img P v n, image seedCode = .ok img ∧ decodePayload (elf img).data.toList = some P ∧
      RSteps P 0 (initialTarget selfText) 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      output (targetMemory GP_VA v) = (elf img).data.toList ∧
      Generation (output (targetMemory GP_VA v)) := by
  obtain ⟨img,h,g⟩ := reboot checked
  have reboot_generation := g
  obtain ⟨P,v,n,dec,run,halt,out,_⟩ := g
  exact ⟨img,P,v,n,h,dec,run,halt,out,by rw [out]; exact reboot_generation⟩

end FormLang.Stage2.NativeBootstrap
