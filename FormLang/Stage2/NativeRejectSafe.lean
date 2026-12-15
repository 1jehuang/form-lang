import FormLang.Stage2.NativeSafeRun
import FormLang.Stage2.ValidatedSafe

/-! On rejection the production compiler only runs validation and clears the
publication slots. Neither the frontend pipeline nor the translator is entered. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost SelfHost.Stage1 Front Backend.Rv64 SafeLink

private theorem reject_tail (front back : Stmt) (s : MSt) (bad : s.regs 23 ≠ 0) :
    ∃ u, Run (.seq (.ifz 23 front SysCompiler.failureStmt) (guarded back)) s u := by
  have len : 0x1200 ≤ LENW ∧ LENW < Resource.memoryEnd := by decide
  have elf : 0x1200 ≤ NativePass.elf - 1 ∧ NativePass.elf - 1 < Resource.memoryEnd := by decide
  unfold guarded SysCompiler.failureStmt
  -- The failure store makes the guard compute 1 - 0, skipping the native body.
  exact ⟨_, .seq (.ifz_nz bad (.seq (.basic trivial) (.seq (.basic trivial) (.basic len)))) <|
    .seq (.basic trivial) <| .seq (.basic trivial) <| .seq (.basic elf) <|
    .seq (.basic trivial) <| .seq (.basic len) <|
    .seq (.basic trivial) <| .seq (.basic trivial) <| .ifz_nz Nat.one_ne_zero .skip⟩

private theorem reject_run {s t : MSt} (prefixRun : Run (Sys.gen Validated.check) s t)
    (bad : t.regs 23 ≠ 0) : ∃ u, Run program s u := by
  rw [split_program]
  obtain ⟨u, tail⟩ := reject_tail pipeline body t bad
  exact ⟨u, .seq prefixRun tail⟩

/-- The rejected path is restricted to high RAM, including both cursor stores. -/
theorem reject_protected {cs s N} (input : Loaded cs s) (small : ∀ c ∈ cs, c < 2^32)
    (bad : ¬Admitted cs) (room : Resource.memoryEnd ≤ N) : Protected seedCode N 0 s := by
  obtain ⟨t, check, _, status⟩ := Validated.safe_check cs input.1 small input.2.1 s input.2.2
  obtain ⟨_, run⟩ := reject_run check (fun h => bad (status.mp h))
  have linked := run.path_of_le room (codeAt_self _)
  rw [Int.zero_add] at linked
  intro q u c i path read
  exact linked.closed (fetch_end _) path read

theorem reject_safe {cs s N} (input : Loaded cs s) (small : ∀ c ∈ cs, c < 2^32)
    (bad : ¬Admitted cs) (room : Resource.memoryEnd ≤ N) : ReachableSafe seedCode N 0 s := by
  intro q u c i path read
  exact (reject_protected input small bad room path read).safe

/-- Rejection clears both cursors even for nonzero initial publication slots. -/
theorem native_reject_safe {cs s gp N t} (input : Loaded cs s) (small : ∀ c ∈ cs, c < 2^32)
    (bad : ¬Admitted cs) (init : Rel gp N s t) (room : Resource.memoryEnd ≤ N) :
    ∃ P n v, lowerA seedCode = .ok P ∧ RSteps P 0 t 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      targetMemory gp v LENW = 0 ∧ targetMemory gp v (NativeElf.base-1) = 0 :=
  native_reject input bad (reject_safe input small bad room) init room

/-- Span-checked malformed bytes reach the monitor from the concrete cold
entry state. No trace, simulation relation or word-size hypothesis is needed. -/
theorem cold_reject {data file : Artifact.Bytes} (span : Artifact.input data = some file)
    (bad : ¬Admitted (Artifact.codes data)) :
    ∃ P n v, lowerA seedCode = .ok P ∧ RSteps P 0 (initialTarget (Artifact.codes data)) 5554 v n ∧
      fetchR P 5554 = some .ecall ∧ targetMemory GP_VA v LENW = 0 ∧
      targetMemory GP_VA v (NativeElf.base-1) = 0 := by
  have small : ∀ c ∈ Artifact.codes data, c < 2^32 := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact Nat.lt_trans x.toNat_lt (by decide : 256 < 2^32)
  have input : Loaded (Artifact.codes data) (initialForm (Artifact.codes data)) :=
    (load_text span ⟨fun _ => 0, fun _ => 0⟩).2
  exact native_reject_safe input small bad
    (initial_rel _ fun c hc => Nat.lt_trans (small c hc) (by decide)) (Nat.le_refl _)

end FormLang.Stage2.NativeBootstrap
