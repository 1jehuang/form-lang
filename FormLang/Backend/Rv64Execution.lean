import FormLang.Backend.Rv64ZeroProof
import FormLang.Sys.Encode

/-!
# Execution of the production RV64 payload

`Reloc.words_correct` follows the same two-pass path as `image`. PCs count
instructions, not bytes. Dynamic counts exclude the terminating ECALL.
`Reloc.fetched_correct` accepts the loaded Form machine runs produced by
`source_to_binary`, so the caller need not construct a second counted trace.
-/

namespace FormLang.Backend.Rv64
open Isa

/-- Only executed instructions must satisfy the overflow and window checks. -/
def ReachableSafe (C : List Instr) (N : Nat) (a : Int) (s : MSt) : Prop :=
  ∀ {pc u c i}, Steps C a s pc u c → fetch C pc = some i → Safe N i u

/-- Reconstruct the ordinary dynamic count, including repeated visits to branches. -/
theorem SRun.of_fetched {C N a s b u c mem base}
    (run : StepsF (fetchW (loadImg mem base (assemble C)) base C.length) a s b u c)
    (safe : ReachableSafe C N a s) : ∃ n, SRun C N a s b u c n := by
  induction run with
  | refl => exact ⟨0, .refl⟩
  | step hf hs _ ih =>
    rw [fetchW_load] at hf
    obtain ⟨n, tail⟩ := ih (fun h hi => safe (.step hf hs h) hi)
    exact ⟨_, .step hf hs (safe .refl hf) tail⟩

/-- The last word is reached in both modes. Only straight-line zero-temp
programs can use the payload length instead of the dynamic execution count. -/
theorem Reloc.words_correct {C ws gp N s s' c n t} (hw : Reloc.words C = .ok ws)
    (run : SRun C N 0 s C.length s' c n) (hr : Rel gp N s t) :
    Steps C 0 s C.length s' c ∧ ∃ P t', Reloc.program C = .ok P ∧ ws = P.map RInstr.encode ∧
      RSteps P 0 t (ws.length - 1 : Nat) t' (if usesZeroTemp C then ws.length - 1 else n) ∧
      Rel gp N s' t' ∧ fetchR P (ws.length - 1 : Nat) = some .ecall := by
  obtain ⟨P, hp, hw⟩ := bind_ok hw
  cases hw
  have hl : lowerProgram C = .ok P := by rwa [← Reloc.program_eq]
  refine ⟨run.toSteps, P, ?_⟩
  rw [List.length_map]
  cases hz : usesZeroTemp C with
  | true =>
    obtain ⟨_, t', ht⟩ := lowerProgram_zero_correct hz hl run hr
    exact ⟨t', hp, rfl, ht⟩
  | false =>
    obtain ⟨_, t', ht⟩ := lowerProgram_ordinary_correct hz hl run hr
    have ha : lowerA C = .ok P := by simpa [lowerProgram, hz] using hl
    obtain ⟨pre, he, len⟩ := (lowerFrom_layout C C 0 P ha).2
    have endPC : P.length - 1 = start C C.length := by simp [he, len, start_len]
    rw [endPC]
    exact ⟨t', hp, rfl, ht⟩

/-- From a loaded Form program to native execution, with no assumed dynamic count. -/
theorem Reloc.fetched_correct {C ws gp N s s' c t mem base}
    (hw : Reloc.words C = .ok ws)
    (run : StepsF (fetchW (loadImg mem base (assemble C)) base C.length) 0 s C.length s' c)
    (safe : ReachableSafe C N 0 s) (hr : Rel gp N s t) :
    ∃ n P t', SRun C N 0 s C.length s' c n ∧ Reloc.program C = .ok P ∧ ws = P.map RInstr.encode ∧
      RSteps P 0 t (ws.length - 1 : Nat) t' (if usesZeroTemp C then ws.length - 1 else n) ∧
      Rel gp N s' t' ∧ fetchR P (ws.length - 1 : Nat) = some .ecall := by
  obtain ⟨n, counted⟩ := SRun.of_fetched run safe
  obtain ⟨P, t', ht⟩ := (Reloc.words_correct hw counted hr).2
  exact ⟨n, P, t', counted, ht⟩

end FormLang.Backend.Rv64
