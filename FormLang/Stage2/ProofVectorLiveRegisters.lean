import FormLang.Stage2.ProofVectorLiveMachine

/-!
# Register-only steps of the live mixed machine

The optional word map is a frame for non-memory operations, including
control flow and vector setup. This also preserves absence of a normal
successor, in particular at EBREAK. No fetch or RAM invariant is needed.
-/
namespace FormLang.Stage2.ProofVector.Live
open Simd.VectorPatch (Machine Env Op issue branch vector)
open Simd.VectorMixed (execute execute_beq jump)

variable {d : Boot.Input} {t : NativeBootStub.State} {e : Env} {op : Op}
  {i j : Nat} {c u : CPU} {v : Machine}

private theorem exec_registers (nonmem : memory op = false) :
    Exec d t e op i c j u ↔ Registers e op i c j u := by
  cases op with
  | rv ins => cases ins <;> first | rfl | contradiction
  | unit64 => contradiction
  | _ => rfl

/-- Replacing the input word map replaces only the result's word map.
`Option.map` leaves a missing step missing, regardless of the backing. -/
private theorem execute_frame (nonmem : memory op = false) (m n : Simd.Mem) :
    execute e i (c.machine m) op = (execute e i (c.machine n) op).map fun p =>
      (p.1, ⟨p.2.x, p.2.cfg, p.2.vec.regs, m⟩) := by
  have jump_frame (δ : Int) : jump i δ (c.machine m) = (jump i δ (c.machine n)).map fun p =>
      (p.1, ⟨p.2.x, p.2.cfg, p.2.vec.regs, m⟩) := by
    unfold jump
    split <;> rfl
  have rd (mem : Simd.Mem) (r : Nat) : (c.machine mem).rd r = c.rd r := rfl
  cases op with
  | rv ins =>
    cases ins with
    | ld | sd => contradiction
    | j δ => exact jump_frame δ
    | beq a b δ =>
      simp only [execute_beq, rd]
      split
      · exact jump_frame δ
      · rfl
    | _ => rfl
  | unit64 => contradiction
  | bltu a b δ =>
    by_cases take : c.rd a < c.rd b <;> by_cases pos : 0 < δ <;>
      simp only [execute, issue, rd, take, branch, pos, ↓reduceIte] <;> rfl
  | bgeu a b δ =>
    by_cases take : c.rd b ≤ c.rd a <;> by_cases pos : 0 < δ <;>
      simp only [execute, issue, rd, take, branch, pos, ↓reduceIte] <;> rfl
  | csrsStatus =>
    cases h : e.writableVS <;> simp only [execute, issue, h] <;> rfl
  | vset4 =>
    cases h : c.cfg.enabled <;> simp only [execute, issue, CPU.machine, h] <;> rfl
  | ebreak => rfl
  | _ =>
    by_cases ready : c.cfg.ready <;>
      simp only [execute, issue, vector, CPU.machine, ready, ↓reduceIte] <;> rfl

theorem registers_project (nonmem : memory op = false) (step : Exec d t e op i c j u) :
    execute e i (c.project d) op = some (j, u.project d) ∧ u.ram = c.ram := by
  obtain ⟨w, run, rfl⟩ := (exec_registers nonmem).mp step
  refine ⟨?_, rfl⟩
  rw [CPU.project, execute_frame nonmem _ (fun _ => none), run]
  rfl

theorem registers_lift (nonmem : memory op = false)
    (step : execute e i (c.project d) op = some (j, v)) :
    ∃ u, Exec d t e op i c j u ∧ u.project d = v := by
  rw [CPU.project, execute_frame nonmem _ (fun _ => none)] at step
  obtain ⟨⟨k, w⟩, run, eq⟩ := Option.map_eq_some_iff.mp step
  cases eq
  exact ⟨⟨w.x, w.cfg, w.vec.regs, c.ram⟩, (exec_registers nonmem).mpr ⟨w, run, rfl⟩, rfl⟩

end FormLang.Stage2.ProofVector.Live
