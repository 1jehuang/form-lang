import FormLang.Stage2.NativePass

/-! The far-exit loop is one linked Form ISA fragment. Its jumps cross the
boundaries of the individual `asm` statements, so we reason about the compiled
code rather than assuming that each `asm` runs to its own end. -/
namespace FormLang.Stage2.NativePass
open Isa

/-- The body starts at offset three, followed by the back edge. -/
def loopCode (r : Nat) (D : List Instr) : List Instr :=
  ([.bz r 2] ++ ([.jmp 2] ++ [.jmp (D.length + 2)])) ++
    (D ++ [.jmp (-(D.length + 3 : Int))])

theorem loop_compile (r base : Nat) (body : Sys.Sys Unit) :
    compile (Sys.gen (loop r body) base) = loopCode r (compile (Sys.gen body base)) := rfl

variable {C D : List Instr} {p : Int} {r : Nat} {s t : MSt} {c : Cost Res}

/-- Zero takes the conditional and the long jump, skipping even the back edge. -/
theorem loop_exit (atLoop : CodeAt C p (loopCode r D)) (zero : s.regs r = 0) :
    Steps C p s (p + (loopCode r D).length) s (brC + brC) := by
  unfold loopCode at atLoop ⊢
  have test := step_one (st := s) atLoop.left.left
  have exit := step_one (st := s) atLoop.left.right.right
  simp only [stepI, zero, ite_true, List.length_singleton] at test exit
  refine (test.trans (exit.cast ?_ rfl rfl)).cast rfl ?_ rfl
  · omega
  · simp; omega

/-- Nonzero skips the exit jump with no data effect. -/
theorem loop_enter (atLoop : CodeAt C p (loopCode r D)) (nz : s.regs r ≠ 0) :
    Steps C p s (p + 3) s (brC + brC) := by
  unfold loopCode at atLoop
  have test := step_one (st := s) atLoop.left.left
  have skip := step_one (st := s) atLoop.left.right.left
  simp only [stepI, nz, ite_false, List.length_singleton] at test skip
  exact (test.trans skip).cast rfl (by omega) rfl

/-- An arbitrary body run composes with both jumps, returning to the guard. -/
theorem loop_iteration (atLoop : CodeAt C p (loopCode r D)) (nz : s.regs r ≠ 0)
    (body : Steps D 0 s D.length t c) :
    Steps C p s p t (brC + brC + c + brC) := by
  have enter := loop_enter atLoop nz
  unfold loopCode at atLoop
  have run := body.shift atLoop.right.left
  have back := step_one (st := t) atLoop.right.right
  simp only [stepI] at back
  refine ((enter.trans (run.cast ?_ rfl rfl)).trans back).cast rfl ?_ rfl
  · simp
  · simp; omega

/-- A terminating ordinary while run gives the same state under the trampoline.
The extra cost is one unconditional jump per guard test, including the last. -/
theorem loop_simulation {b : Stmt} (atLoop : CodeAt C p (loopCode r (compile b)))
    (run : Eval (.whilenz r b) s t c) :
    ∃ n : Nat, Steps C p s (p + (loopCode r (compile b)).length) t
      (c + mk (n+1) 0 0 (n+1)) := by
  generalize eq : Stmt.whilenz r b = a at run
  induction run with
  | w_z zero =>
    cases eq
    exact ⟨0, loop_exit atLoop zero⟩
  | w_nz nz body _ _ ih =>
    cases eq
    obtain ⟨n, rest⟩ := ih rfl
    refine ⟨n+1, ((loop_iteration atLoop nz (compile_run body)).trans rest).cast rfl rfl ?_⟩
    apply Cost.ext
    funext x
    cases x <;> simp only [Cost.add_get, brC, mk] <;> omega
  | _ => contradiction

/-- Linked correctness for the actual `Sys` generator, at any allocation base. -/
theorem loop_correct {base : Nat} {body : Sys.Sys Unit}
    (atLoop : CodeAt C p (compile (Sys.gen (loop r body) base)))
    (run : Eval (Sys.gen (Sys.whileNz (Sys.arg r) body) base) s t c) :
    ∃ n : Nat, Steps C p s (p + (compile (Sys.gen (loop r body) base)).length) t
      (c + mk (n+1) 0 0 (n+1)) := by
  rw [loop_compile] at atLoop ⊢
  exact loop_simulation atLoop run

/-- Given termination of the structured loop, both compiled images have exactly
the same possible final states. Costs are existential here because they differ. -/
theorem loop_equiv {base : Nat} {body : Sys.Sys Unit}
    (run : Eval (Sys.gen (Sys.whileNz (Sys.arg r) body) base) s t c) (out : MSt) :
    let far := compile (Sys.gen (loop r body) base)
    let near := compile (Sys.gen (Sys.whileNz (Sys.arg r) body) base)
    (∃ cost, Steps far 0 s far.length out cost) ↔
      (∃ cost, Steps near 0 s near.length out cost) := by
  obtain ⟨_, farRun⟩ := loop_correct (codeAt_self _) run
  rw [Int.zero_add] at farRun
  have nearRun := compile_run run
  constructor
  · rintro ⟨_, h⟩
    rw [(Steps.det (fetch_end _) h farRun).1]
    exact ⟨_, nearRun⟩
  · rintro ⟨_, h⟩
    rw [(Steps.det (fetch_end _) h nearRun).1]
    exact ⟨_, farRun⟩

end FormLang.Stage2.NativePass
