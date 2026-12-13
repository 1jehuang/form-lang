import Lean
import FormLang.Backend.X64GuardEnv

/-! Regressions: drained loads survive a peer writing the very cell loaded. -/
namespace FormLang.Backend.X64.TsoCfg.GuardEnv.Regression
open Isa Sys.Tso Control.Fence

private def zero : Nat → Nat := fun _ => 0
private def loop : List Control.Instr :=
  [.effect (.basic (.ld 0 1)), .effect (.basic (.st 1 0)), .branchZero 0 0]
private def clean : Control.Machine := ⟨[⟨loop,0,zero,[]⟩],zero⟩
private def image : List XInstr :=
  [.mfence, .ld 0 1, .jmp 1, .st 1 0, .jmp 1, .test 0, .jz (-6)]
example : lower (place loop) = image := rfl

private theorem words : WordInv clean := by
  refine ⟨fun _ => by simp [clean,zero,W64],?_⟩
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  refine ⟨?_,fun _ => by simp [zero,W64],by simp⟩
  intro o ho
  simp [loop] at ho
  rcases ho with rfl | rfl <;> trivial

/-- Peer value written at the loaded cell 0, a full-width word. -/
private def peer : Nat → Nat := upd zero 0 (W64 - 1)

private def s0 : Machine := ⟨[⟨image,0,zero,[],false⟩],zero⟩
private def s1 : Machine := ⟨[⟨image,0,zero,[],false⟩],peer⟩
private def s2 : Machine := ⟨[⟨image,1,zero,[],false⟩],peer⟩

/-- Foreign write to the shared cell, then the guard; the load is next. -/
theorem trace : Prefix.Trace EnvStep (compileMachine (transform clean)) [s0,s1,s2] := by
  have f : EnvStep s0 s1 := Or.inr ⟨rfl,fun a => by
    simp only [s1,peer,upd,zero]; split <;> simp [W64]⟩
  have g : EnvStep s1 s2 :=
    Or.inl ⟨0,by simp [s1],_,_,.issue (.data (i := .mfence) rfl .fence),rfl⟩
  exact .next f (.next g (.stop _))

theorem drained_after_peer : (s2.cpus[0]).buf = [] :=
  load_drained trace words (by simp [clean]) (x := s2) (by simp) (by simp [s2])
    (rd := 0) (ra := 1) rfl

/-- Control: without guards the same shape loads with a pending store. -/
private def raw : List XInstr := [.st 1 0, .ld 0 1]
example : ∃ y, Step ⟨[⟨raw,0,fun _ => 1,[],false⟩],zero⟩ y ∧
    ∃ u ∈ y.cpus, fetch u = some (.ld 0 1) ∧ u.buf ≠ [] := by
  refine ⟨_,⟨0,by simp,_,_,.issue (.data (i := .st 1 0) rfl .store),rfl⟩,_,.head _,rfl,by simp⟩

open Lean in
run_meta do
  for n in #[``env_sim, ``load_drained, ``place_safe_env, ``drained_after_peer] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.GuardEnv.Regression
