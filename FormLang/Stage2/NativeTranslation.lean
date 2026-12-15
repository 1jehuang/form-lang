import FormLang.Stage2.NativeSelfHosting
import FormLang.Stage2.NativeConstant

/-! Structural fidelity, not just equality of results on executed paths. Read
the actual ELF back into words. Every Form record, even one skipped by a jump,
owns exactly its fixed RV64 expansion, in order. The only extra payload word
is the terminal ECALL. Scope: the ordinary scalar Sys backend, not the named
expression frontend, a run-time instruction count, or a cycle guarantee. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64

private theorem chunk_width {C pc i chunk} (ok : lowerI C pc i = .ok chunk) :
    1 ≤ chunk.length ∧ chunk.length ≤ 8 := by
  cases i with
  | bz | jmp => rw [lowerI_len ok]; simp [rvLen]
  | basic b =>
    change lowerB b = .ok chunk at ok
    cases b with
    | li d n =>
      obtain ⟨_, fit, rfl⟩ := lowerB_li ok
      exact NativeConstant.liS_length _ _ fit
    | add => rw [(lowerB_add ok).2.2.2]; simp
    | sub => rw [(lowerB_sub ok).2.2.2]; simp
    | ld => rw [(lowerB_ld ok).2.2]; simp
    | st => rw [(lowerB_st ok).2.2]; simp
    | fence => cases ok; decide
    | ldw | stw => cases ok

/-- Offsets are in 32-bit words from the start of the payload. `start C 0`
is zero. Each half-open interval ends at the start of the next one. -/
def FaithfulTranslation (C : List Instr) (file : Artifact.Bytes) : Prop :=
  ∃ words, payloadWords file = some words ∧
    words.drop (start C C.length) = [ecall] ∧
    ∀ k (hk : k < C.length), ∃ chunk,
      lowerI C k C[k] = .ok chunk ∧ 1 ≤ chunk.length ∧ chunk.length ≤ 8 ∧
      start C (k+1) = start C k + chunk.length ∧
      (words.drop (start C k)).take chunk.length = chunk.map RInstr.encode

theorem faithful_image {C xs} (ok : lowerA C = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    FaithfulTranslation C (compilerImage xs).data.toList := by
  obtain ⟨layout, pre, endEq, len⟩ := lowerFrom_layout C C 0 xs ok
  refine ⟨_, reload ok size, ?_, ?_⟩
  · rw [start_len, ← len, endEq, List.map_append, ← List.length_map (f := RInstr.encode),
      List.drop_left]
    rfl
  · intro k hk
    obtain ⟨chunk, before, after, emit, split, offset⟩ := layout k hk
    rw [Nat.zero_add] at emit
    have width := chunk_width emit
    refine ⟨chunk, emit, width.1, width.2, ?_, ?_⟩
    · rw [start_succ C hk, lowerI_len emit]
    · change before.length = start C k at offset
      rw [split, List.append_assoc, List.map_append, ← offset,
        ← List.length_map (f := RInstr.encode) (as := before), List.drop_left,
        List.map_append, ← List.length_map (f := RInstr.encode) (as := chunk), List.take_left]

/-- Connect the per-record guarantee to the guest's output cursor and the
same byte string used by the publication contract, not a second compilation. -/
theorem compile_faithful {data file : Artifact.Bytes} (span : Artifact.input data = some file)
    {p xs} (hp : Front.parse (Artifact.codes data) = some p)
    (fit : Validated.WordsFit (Artifact.codes data)) (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) :
    ∃ img P n v, image seedCode = .ok img ∧ decodePayload (elf img).data.toList = some P ∧
      RSteps P 0 (initialTarget (Artifact.codes data)) 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      let bytes := output (targetMemory GP_VA v)
      FaithfulTranslation (compile p) bytes ∧ Commit (targetMemory GP_VA v) data.length bytes := by
  obtain ⟨img,P,n,v,seed,decoded,run,halt,out,commit⟩ := compile_file span hp fit ok size
  refine ⟨img,P,n,v,seed,decoded,run,halt,?_⟩
  dsimp only
  rw [out]
  exact ⟨faithful_image ok size,commit⟩

end FormLang.Stage2.NativeBootstrap
