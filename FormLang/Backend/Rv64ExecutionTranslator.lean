import FormLang.Backend.Rv64Execution
import FormLang.Stage2.NativeLoop

/-!
# Running the native translator and its published code

This connects two payloads, not a self-modifying execution. The translator
writes one encoded instruction per doubleword. Loading that list as the next
program is a separate host operation. Both CPU runs use `RSteps`, so the
encoding, physical loader, MMU and trap implementation remain outside the proof.
-/

namespace FormLang.Stage2.NativeRuntime
open Isa NativeCompiler SelfHost Backend.Rv64

set_option maxRecDepth 5000 in
set_option maxHeartbeats 600000 in
/-- One static kernel computation for the fixed translator, not one check per
input. This checks all its register and relocation constraints without trusting
native evaluation or embedding the expanded 583-word witness in the proof. -/
theorem translator_accepted : (Reloc.words (compile translator)).toOption.isSome = true := by
  decide +kernel

private theorem get_words {x : Except String (List Nat)} (ok : x.toOption.isSome = true) :
    ∃ ws, x = .ok ws := by
  cases x with
  | error => contradiction
  | ok ws => exact ⟨ws, rfl⟩

/-- Native execution of the actual compiler loop and its branches. The input
is the supported straight-line subset of `NativeCompiler`. Output status,
end cursor, exact words, and frame are observed at native byte addresses.
The caller supplies the dynamic safety conditions, not an execution trace. -/
theorem translator_native (bs : List Basic) (ok : ∀ b ∈ bs, Supported (.basic b))
    {s : MSt} (input : At s.mem inputBase (assemble (bs.map Instr.basic)))
    (count : s.mem (inputBase-1) = bs.length)
    (fits : inputBase + 4*bs.length ≤ outputBase)
    {gp N t} (hr : Rel gp N s t) (room : outputBase + 4*bs.length + 1 ≤ N)
    (safe : ReachableSafe (compile translator) N 0 s) :
    ∃ P pc t' n ws, Reloc.program (compile translator) = .ok P ∧
      RSteps P 0 t pc t' n ∧ fetchR P pc = some .ecall ∧
      Reloc.words (bs.map Instr.basic) = .ok ws ∧
      At (fun a => t'.mem (gp + 8*a)) outputBase ws ∧
      t'.mem (gp + 8*(outputBase-1)) = outputBase + ws.length ∧
      t'.mem (gp + 8*(outputBase-2)) = 0 ∧
      ∀ a < N, a < outputBase-2 ∨ outputBase + ws.length ≤ a →
        t'.mem (gp + 8*a) = t.mem (gp + 8*a) := by
  obtain ⟨binary, compiled⟩ := get_words translator_accepted
  obtain ⟨out, c, ws, run, ref, written, endp, flag, len, frame⟩ :=
    translator_fetched bs ok s input count fits 0
  generalize compile translator = code at compiled run safe ⊢
  obtain ⟨n, P, t', _, hp, _, native, related, halt⟩ :=
    Reloc.fetched_correct compiled run safe hr
  refine ⟨P, _, t', _, ws, hp, native, halt, by rwa [Reloc.words_eq], ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (related.mem (outputBase + i) (by omega)).trans (written i hi)
  · exact (related.mem (outputBase - 1) (by omega)).trans endp
  · exact (related.mem (outputBase - 2) (by omega)).trans flag
  · intro a ha away
    rw [related.mem a ha, hr.mem a ha, frame a away]

/-- After publication, an independently initialized target can run the exact
output. This bridge also applies to branch-bearing outputs from other emitters. -/
theorem execute_published {C ws gp N s s' c n t mem base}
    (ref : Reloc.words C = .ok ws) (published : At mem base ws)
    (run : SRun C N 0 s C.length s' c n) (hr : Rel gp N s t) :
    ∃ P t', Reloc.program C = .ok P ∧ At mem base (P.map RInstr.encode) ∧
      RSteps P 0 t (ws.length - 1 : Nat) t' (if usesZeroTemp C then ws.length - 1 else n) ∧
      Rel gp N s' t' ∧ fetchR P (ws.length - 1 : Nat) = some .ecall := by
  obtain ⟨P, t', hp, words, result⟩ := (Reloc.words_correct ref run hr).2
  exact ⟨P, t', hp, words ▸ published, result⟩

end FormLang.Stage2.NativeRuntime
