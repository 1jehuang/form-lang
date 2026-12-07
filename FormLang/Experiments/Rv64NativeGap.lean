import FormLang.Backend.Rv64Proof

/-! The source interface is exactly one `Isa.ld` into source register 0, with any
allocatable address register whose entry value is zero. GP is initialized to the
backend base. The observation is the returned doubleword and unchanged memory;
TP is scratch. Cost counts `RSteps` from entry to the common terminating `ecall`,
excluding the trap. This is not a cycles claim or a bound on other compilers. -/
namespace FormLang.Experiments.Rv64NativeGap
open Backend.Rv64

def source (a : Fin 27) : List Isa.Instr := [.basic (.ld 0 a.val)]
def body (a : Fin 27) : List RInstr := [.slli TP (5+a.val) 3, .add TP TP GP, .ld 5 TP]
def native : List RInstr := [.ld 5 GP, .ecall]
def entry (a : Fin 27) (s : RSt) : Prop := s.x (5+a.val) = 0 ∧ s.x GP = GP_VA
def result (s t : RSt) : Prop := t.rd 5 = s.mem GP_VA ∧ t.mem = s.mem

theorem image_eq (a : Fin 27) : lowerA (source a) = .ok (body a ++ [.ecall]) := by
  have ha : a.val ≤ 26 := by omega
  simp [source, lowerA, lowerFrom, lowerI, lowerB, reg, ha, body] <;> rfl

theorem lowered_run (a : Fin 27) (s : RSt) (h : entry a s) :
    ∃ t, RSteps (body a ++ [.ecall]) 0 s 3 t 3 ∧ result s t := by
  refine ⟨_, run_seq _ [.ecall] (body a) [] s rfl ?_, ?_⟩
  · simp [body, isSeq]
  · obtain ⟨hz,hgp⟩ := h
    simp [result, body, execL, exec1, RSt.rd, RSt.set, Isa.upd, TP, GP, GP_VA] at hgp ⊢
    simp [hz, hgp, wr]

theorem native_run (s : RSt) (h : s.x GP = GP_VA) :
    ∃ t, RSteps native 0 s 1 t 1 ∧ result s t := by
  refine ⟨_, run_seq _ [.ecall] [.ld 5 GP] [] s rfl (by simp [isSeq]) , ?_⟩
  simp [result, execL, exec1, RSt.rd, RSt.set, Isa.upd, GP, h] at *

/-- No choice of address register in this interface even reaches the trap in
one step, regardless of initial state. In contrast `native_run` meets the
observation at that cost for every admissible entry. -/
theorem no_exact_match (a : Fin 27) (P : List RInstr) (hc : lowerA (source a) = .ok P)
    (s t : RSt) (pc : Int) (halt : fetchR P pc = some .ecall) : ¬ RSteps P 0 s pc t 1 := by
  rw [image_eq] at hc
  cases hc
  intro run
  cases run with
  | step hf hn tail =>
    change some (RInstr.slli TP (5+a.val) 3) = _ at hf
    cases hf
    change some (1 : Int) = _ at hn
    cases hn
    cases tail
    change some (RInstr.add TP TP GP) = some RInstr.ecall at halt
    cases halt

end FormLang.Experiments.Rv64NativeGap
