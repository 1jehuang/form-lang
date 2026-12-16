import FormLang.Stage2.NamedControlImage

/-!
# Sys A handoff and native relocation for named scalar control flow

The displacement checks below are derived for the *expanded* RV64 image.
A short gate spans two one-word transfers. An arbitrary direct jump fits
because every row expands to at most eight words and the row count is
strictly below 16384. The decoded native Sys compiler produces a faithful
translation, not a guarantee of safe native execution of an arbitrary user
program. The exact application path equivalence is for the Form ISA.
-/
namespace FormLang.Stage2.NamedControl
open Isa NativeBootstrap SelfHost
open NamedScalar (sysA view State)
open Backend.Rv64 (RInstr rvLen lowerI lowerUsing tgt reg start start_succ fits lowerFrom lowerA
  image elf RSteps fetchR GP_VA)

variable {n : Nat} {p : List (Cmd n)} {code : List Instr} {k : Nat}

namespace Certified

private theorem row_width (ok : Certified code) (atRow : k < code.length) :
    rvLen code[k] ≤ 8 := by
  have good := row_ok ok k atRow
  cases h : code[k] with
  | basic b =>
    rw [h] at good
    obtain ⟨xs, block, len⟩ := NamedScalar.chunk (b := b) good
    simp [rvLen, block, len]
  | bz | jmp => simp [rvLen]

theorem start_bound (ok : Certified code) (atPos : k ≤ code.length) :
    start code k ≤ 8 * k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [start_succ _ atPos]
    have := row_width ok atPos
    have := ih (by omega)
    omega

/-- Skip exactly one native jump. The instruction following the `bz`
could be the fixed skip or the symbolic jump, but cannot be a long literal. -/
theorem native_gate (ok : Certified code) (atRow : k < code.length) {r : Nat} {d : Int}
    (bz : code[k] = .bz r d) :
    d = 2 ∧ start code (k+2) = start code k + 2 ∧
    lowerI code k (.bz r d) = .ok [.beq (5+r) 0 2] := by
  have good := row_ok ok k atRow
  rw [bz] at good
  obtain ⟨home, rfl, inRange, j, next⟩ := good
  rw [List.head?_drop, List.getElem?_eq_getElem inRange] at next
  have delta : start code (k+2) = start code k + 2 := by
    rw [start_succ _ inRange, start_succ _ atRow, bz, Option.some.inj next]; rfl
  have resolved : tgt code k 2 = .ok 2 := by
    rw [tgt, ite_eq_right (by omega)]
    rw [show ((k : Int) + 2).toNat = k+2 by omega, delta]
    congr 1; omega
  exact ⟨rfl, delta, by simp [lowerI, lowerUsing, resolved, reg, home,
    bind, Except.bind, pure, Except.pure, show fits 8 13 = true by decide]⟩

/-- The RV64 J displacement is relative to the jump itself, after variable
width lowering. The target may be row 0, the terminal `ecall`, or this row. -/
theorem native_jump (ok : Certified code) (atRow : k < code.length) {d : Int}
    (jmp : code[k] = .jmp d) :
    let i := ((k : Int) + d).toNat
    let off := (start code i : Int) - start code k
    0 ≤ (k : Int) + d ∧ i ≤ code.length ∧ fits (4 * off) 21 = true ∧
      lowerI code k (.jmp d) = .ok [.j off] := by
  have good := row_ok ok k atRow
  rw [jmp, RowOK] at good
  let i := ((k : Int) + d).toNat
  let off := (start code i : Int) - start code k
  have within : i ≤ code.length := by unfold i; omega
  have fit : fits (4 * off) 21 = true := by
    apply (NativeBranch.jump_guard _ _).mp
    have := start_bound ok within
    have := start_bound ok (Nat.le_of_lt atRow)
    have := ok.1
    unfold NativeBranch.inRange
    split <;> omega
  have resolved : tgt code k d = .ok off := by rw [tgt, ite_eq_right (by omega)]
  exact ⟨good.1, within, fit, by
    simp [lowerI, lowerUsing, resolved, fit, bind, Except.bind, pure, Except.pure]; rfl⟩

private theorem lower_row (ok : Certified code) (atRow : k < code.length) :
    ∃ xs, lowerI code k code[k] = .ok xs ∧ xs.length ≤ 8 := by
  cases eq : code[k] with
  | basic b =>
    have good := row_ok ok k atRow
    rw [eq] at good
    exact NamedScalar.chunk good
  | bz => exact ⟨_, (native_gate ok atRow eq).2.2, by simp⟩
  | jmp => exact ⟨_, (native_jump ok atRow eq).2.2.2, by simp⟩

private theorem lower_block (k : Nat) (tail : List Instr)
    (each : ∀ i (h : i < tail.length), ∃ xs, lowerI code (k+i) tail[i] = .ok xs ∧ xs.length ≤ 8) :
    ∃ xs, lowerFrom code k tail = .ok xs ∧ xs.length ≤ 8 * tail.length + 1 := by
  induction tail generalizing k with
  | nil => exact ⟨[.ecall], rfl, by decide⟩
  | cons i tail ih =>
    obtain ⟨xs, first, width⟩ := each 0 (by simp)
    obtain ⟨ys, rest, bound⟩ := ih (k+1) (by
      intro j hj
      rw [show k+1+j = k+(j+1) by omega]
      exact each (j+1) (Nat.succ_lt_succ hj))
    change lowerI code k i = _ at first
    refine ⟨xs ++ ys, ?_, by rw [List.length_append, List.length_cons]; omega⟩
    simp [lowerFrom, first, rest, bind, Except.bind, pure, Except.pure]

theorem native_bound (ok : Certified code) :
    ∃ xs, lowerA code = .ok xs ∧ xs.length ≤ 8 * code.length + 1 ∧ xs.length * 4 ≤ 0xec000 := by
  obtain ⟨xs, native, bound⟩ := lower_block (code := code) 0 code (by
    intro i hi; rw [Nat.zero_add]; exact lower_row ok hi)
  have := ok.1
  exact ⟨xs, native, bound, by omega⟩

end Certified

theorem start_bound (ok : lower p = some code) (atPos : k ≤ code.length) :
    start code k ≤ 8 * k := (record_bounds ok).start_bound atPos

theorem native_gate (ok : lower p = some code) (atRow : k < code.length) {r : Nat} {d : Int}
    (bz : code[k] = .bz r d) :
    d = 2 ∧ start code (k+2) = start code k + 2 ∧
    lowerI code k (.bz r d) = .ok [.beq (5+r) 0 2] := (record_bounds ok).native_gate atRow bz

theorem native_jump (ok : lower p = some code) (atRow : k < code.length) {d : Int}
    (jmp : code[k] = .jmp d) :
    let i := ((k : Int) + d).toNat
    let off := (start code i : Int) - start code k
    0 ≤ (k : Int) + d ∧ i ≤ code.length ∧ fits (4 * off) 21 = true ∧
      lowerI code k (.jmp d) = .ok [.j off] := (record_bounds ok).native_jump atRow jmp

theorem native_bound (ok : lower p = some code) :
    ∃ xs, lowerA code = .ok xs ∧ xs.length ≤ 8 * code.length + 1 ∧ xs.length * 4 ≤ 0xec000 :=
  (record_bounds ok).native_bound

/-- The decoded compiler, initialized with the specific decimal assembly
bytes, reaches its own final ECALL with the expected committed payload. -/
def NativeOutput (code : List Instr) : Prop :=
  ∃ img P k v, image seedCode = .ok img ∧ decodePayload (elf img).data.toList = some P ∧
    RSteps P 0 (initialTarget (sysA code)) 5554 v k ∧ fetchR P 5554 = some .ecall ∧
    let bytes := output (targetMemory GP_VA v)
    FaithfulTranslation code bytes ∧ Commit (targetMemory GP_VA v) (sysA code).length bytes

theorem Certified.sysA_faithful (ok : Certified code) (fit : (sysA code).length ≤ Resource.maxText) :
    NativeOutput code := by
  obtain ⟨data, file, codes, span⟩ := NamedScalar.framed fit
  obtain ⟨xs, native, _, bound⟩ := ok.native_bound
  have parsed : Front.parse (Artifact.codes data) = some (.asm code) := by
    rw [codes]; exact NamedScalar.parse_sysA code
  have words : Validated.WordsFit (Artifact.codes data) := by rw [codes]; exact ok.sysA_words
  have result := compile_faithful (xs := xs) span parsed words native bound
  have len : data.length = (sysA code).length := by rw [← codes, Artifact.codes, List.length_map]
  rw [codes, len] at result
  exact result

theorem sysA_faithful (ok : lower p = some code) (fit : (sysA code).length ≤ Resource.maxText) :
    NativeOutput code := (record_bounds ok).sysA_faithful fit

/-- The published Form bytes, fetched with separate instruction memory,
realize exactly the source terminating runs and their costs. -/
def FormOutput (p : List (Cmd n)) (code : List Instr) (compiler : MSt) : Prop :=
  let input := {compiler with mem := loadImg compiler.mem Front.TXT (sysA code ++ [0])}
  ∃ out c, FetchRun input entryPC out c ∧ out.mem LENW = OUT + 4 * code.length ∧
    let count := out.mem LENW - OUT
    let bytes := Artifact.dump out.mem count
    let ws := HostPacking.unpack 8 bytes count
    bytes.length = 32 * code.length ∧ ws = assemble code ∧ decodeAll ws = some code ∧
    ∀ s base b cost, Path p p (view n s) [] b cost ↔
      ∃ t, StepsF (fetchW (loadImg s.mem base ws) base code.length) 0 s code.length t cost ∧
        view n t = b

private theorem fetched_iff {s t : MSt} {c : Cost Res} (base : Nat) :
    StepsF (fetchW (loadImg s.mem base (assemble code)) base code.length) 0 s code.length t c ↔
      Steps code 0 s code.length t c := by
  refine ⟨?_, StepsF.of_steps (fetchW_load _ _ _)⟩
  have aux {i j : Int} {u v : MSt} {d : Cost Res}
      (h : StepsF (fetchW (loadImg s.mem base (assemble code)) base code.length) i u j v d) :
      Steps code i u j v d := by
    induction h with
    | refl => exact .refl
    | step hf hs _ ih => rw [fetchW_load] at hf; exact .step hf hs ih
  exact aux

theorem sysA_form (ok : lower p = some code) (fit : (sysA code).length ≤ Resource.maxText)
    (compiler : MSt) : FormOutput p code compiler := by
  obtain ⟨_, _, codes, span⟩ := NamedScalar.framed fit
  have loaded := (load_text span compiler).2
  rw [codes] at loaded
  obtain ⟨out, c, path, data, stop, _⟩ :=
    accepted loaded (NamedScalar.parse_sysA code) (sysA_words ok)
  change At out.mem OUT (assemble code) at data
  change out.mem LENW = OUT + (assemble code).length at stop
  have pack : HostPacking.pack 8 (assemble code) =
      some ((assemble code).flatMap (Backend.Rv64.le · 8)) :=
    HostPacking.pack_exact.mpr ⟨by decide, image_words ok, rfl⟩
  refine ⟨out, c, StepsF.of_steps (fetchW_load _ _ _) path, by rw [stop, assemble_length], ?_⟩
  dsimp only
  rw [stop, Nat.add_sub_cancel_left, Artifact.dump_exact data, HostPacking.unpack_pack pack]
  refine ⟨by rw [HostPacking.pack_length pack, assemble_length]; omega, rfl, decode_assemble _, ?_⟩
  intro s base b cost
  simp only [fetched_iff, terminates_iff ok]

end FormLang.Stage2.NamedControl
