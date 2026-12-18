import FormLang.Backend.Rv64Proof
import FormLang.Sys.Core

/-! `lowerA` below denotes the legacy generic core; the normal emitter uses
`lowerProgram`. The regression at the end closes the historical separation on
that path. Neither core nor new result makes a hardware cycle claim.
The source interface is exactly one `Isa.ld` into source register 0, with any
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
  simp [source, lowerA, lowerFrom, lowerI, lowerUsing, lowerB, reg, ha, body] <;> rfl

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

/-! ## Unrestricted source lists, current compiler, safe simulated runs -/
open Isa

private theorem store_cost {C P pc ra rs} (ok : lowerA C = .ok P)
    (hf : fetch C pc = some (.basic (.st ra rs))) : rvLen (.basic (.st ra rs)) = 3 := by
  unfold fetch at hf
  split at hf <;> try contradiction
  obtain ⟨hk, hi⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨b, _, _, hb, _, _⟩ := (lowerFrom_layout C C 0 P ok).1 pc.toNat hk
  rw [hi] at hb
  obtain ⟨ha, hs, _⟩ := lowerB_st hb
  exact rvLen_st ha hs

/-- Independent of program shape, control flow, PCs, and window size. -/
theorem memory_change_cost {C P N a s b u c n} (ok : lowerA C = .ok P)
    (run : SRun C N a s b u c n) (change : s.mem ≠ u.mem) : 3 ≤ n := by
  induction run with
  | refl => exact False.elim (change rfl)
  | @step pc s i pc' s' c stop u rest n hf hs _ _ ih =>
    by_cases same : s.mem = s'.mem
    · have := ih (fun h => change (same.trans h)); omega
    · cases i with
      | basic inst =>
        cases inst <;> simp only [stepI, Prod.mk.injEq] at hs <;> obtain ⟨_, rfl, _⟩ := hs <;> try exact False.elim (same rfl)
        · rw [store_cost ok hf]; omega
        · -- A successful RV64 lowering cannot contain a subword store.
          obtain ⟨_,hk,hi⟩ := fetch_some hf
          obtain ⟨_,_,_,hb,_,_⟩ := (lowerFrom_layout C C 0 P ok).1 pc.toNat hk
          rw [List.getElem?_eq_getElem hk] at hi
          rw [Option.some.inj hi] at hb
          cases hb
      | bz | jmp => simp_all [stepI]

def writeZero (s : MSt) : MSt := {s with mem := upd s.mem 0 (s.regs 0)}
def nativeStore : List RInstr := [.sd 5 GP, .ecall]

/-- Native code implements the complete represented post-state, not just its word zero. -/
theorem native_write {gp N s t} (h : Rel gp N s t) :
    ∃ u, RSteps nativeStore 0 t 1 u 1 ∧ fetchR nativeStore 1 = some .ecall ∧
      Rel gp N (writeZero s) u := by
  refine ⟨_, RSteps.one (i := .sd 5 GP) rfl rfl, rfl, ?_⟩
  refine ⟨h.gpx, h.reg, h.word, ?_, ?_, h.room⟩
  · intro a ha
    change upd t.mem (t.rd GP) (t.rd 5) (gp + 8*a) = upd s.mem 0 (s.regs 0) a
    rw [GP, rd_nz _ (by decide), h.gpx, show t.rd 5 = s.regs 0 from h.rd (r := 0) (by decide)]
    by_cases hz : a = 0
    · simp [hz, upd]
    · simp [upd, hz, show 8*a ≠ 0 by omega, h.mem a ha]
  · intro a ha
    change upd s.mem 0 (s.regs 0) a < _
    by_cases hz : a = 0 <;> simp [upd, hz, h.word 0 (by decide), h.mword a ha]

/-- On inputs where the store is observable, not even a source program chosen
for that individual input can safely implement it at the native cost of one. -/
theorem no_source_write_at_one {N} (s : MSt) (different : s.mem 0 ≠ s.regs 0) :
    ¬ ∃ C P u c, lowerA C = .ok P ∧ SRun C N 0 s C.length u c 1 ∧ u.mem 0 = s.regs 0 := by
  rintro ⟨C, P, u, c, ok, run, wrote⟩
  have := memory_change_cost ok run (fun e => different ((congrFun e 0).trans wrote))
  omega

/-- Concrete nonvacuous separation: one mapped word, initially zero, input one.
The existential input is chosen before the universal exclusion of source lists. -/
theorem store_separation : ∃ (s : MSt) (t u : RSt), Rel GP_VA 1 s t ∧
    RSteps nativeStore 0 t 1 u 1 ∧ fetchR nativeStore 1 = some .ecall ∧
    Rel GP_VA 1 (writeZero s) u ∧
    ¬ ∃ C P v c, lowerA C = .ok P ∧ SRun C 1 0 s C.length v c 1 ∧ v.mem 0 = s.regs 0 := by
  let s : MSt := ⟨fun _ => 1, fun _ => 0⟩
  let t : RSt := ⟨fun r => if r = GP then GP_VA else 1, fun _ => 0⟩
  have h : Rel GP_VA 1 s t := by
    refine ⟨rfl, ?_, fun _ _ => by change 1 < 18446744073709551616; decide, fun _ _ => rfl, fun _ _ => by change 0 < 18446744073709551616; decide, by decide⟩
    intro r _
    simp [s, t, GP, show 5+r ≠ 3 by omega]
  obtain ⟨u, run, halt, post⟩ := native_write h
  exact ⟨s, t, u, h, run, halt, post, no_source_write_at_one s (by decide)⟩

/-- The actual Sys source is ordinary `imm`/`store`. Starting the builder at
27 makes the zero-address scratch virtual; r0..26 and gp stay represented. -/
def sysWrite : Stmt := Sys.gen (do let p ← Sys.imm 0; Sys.store p (Sys.arg 0)) 27

theorem store_gap_closed {gp N s t} (mapped : 0 < N) (h : Rel gp N s t) :
    lowerProgram (compile sysWrite) = .ok nativeStore ∧
    lower (compile sysWrite) = .ok [0x0051b023, 0x00000073] ∧
    ∃ u, RSteps nativeStore 0 t 1 u 1 ∧ fetchR nativeStore 1 = some .ecall ∧
      Rel gp N (writeZero s) u ∧ u.mem gp = s.regs 0 := by
  obtain ⟨u, run, halt, post⟩ := native_write h
  have v := post.mem 0 mapped
  exact ⟨rfl, rfl, u, run, halt, post, by simpa [writeZero, upd] using v⟩

end FormLang.Experiments.Rv64NativeGap
