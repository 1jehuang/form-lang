import FormLang.Stage2.NativeBootstrap
import FormLang.Backend.Rv64Execution

/-!
# Static admission and conditional execution of the production bootstrap seed

Only forward conditional branches occur in this seed. Check their short spans
locally (signed 13-bit byte offset). For jumps in either direction the total
expanded size bounds every span (signed 21-bit byte offset). This avoids
reducing a large relocation array in the kernel. The proof transfers to the
actual two-pass implementation by `Reloc.words_eq`.
-/

namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64

def seedCode := compile program

private def admissible (n k : Nat) (rest : List Instr) : Instr → Bool
  | .basic b => (lowerB b).toOption.isSome
  | .bz r d => decide (r ≤ 26 ∧ 0 ≤ d ∧ k + d.toNat ≤ n ∧
      (((Instr.bz r d :: rest).take d.toNat).map rvLen).sum ≤ 1023)
  | .jmp d => decide (0 ≤ k + d ∧ k + d ≤ (n : Int))

private def check (n : Nat) : Nat → List Instr → Bool
  | _, [] => true
  | k, i :: rest => admissible n k rest i && check n (k+1) rest

private theorem start_bound (C : List Instr) (k : Nat) : start C k ≤ (C.map rvLen).sum := by
  have h := congrArg (fun l => (l.map rvLen).sum) (List.take_append_drop k C)
  simp only [List.map_append, List.sum_append] at h
  unfold start
  omega

private theorem admissible_ok {C : List Instr} {k : Nat} {i rest}
    (small : (C.map rvLen).sum ≤ 262143) (tail : C.drop k = i :: rest)
    (h : admissible C.length k rest i) : ∃ b, lowerI C k i = .ok b := by
  cases i with
  | basic b =>
    simp only [admissible] at h
    change ∃ l, lowerB b = .ok l
    cases e : lowerB b with
    | ok l => exact ⟨l, rfl⟩
    | error => rw [e] at h; contradiction
  | bz r d =>
    simp only [admissible, decide_eq_true_eq] at h
    obtain ⟨hr, hd, hn, hw⟩ := h
    let o := (start C (k + d.toNat) : Int) - start C k
    have ht : tgt C k d = .ok o := by
      unfold tgt
      dsimp only
      rw [ite_eq_right (by omega), show ((k : Int) + d).toNat = k + d.toNat by omega]
    have fit : fits (4 * o) 13 = true := by
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
      unfold o start
      rw [List.take_add, tail, List.map_append, List.sum_append]
      omega
    exact ⟨[.beq (5+r) 0 o], by simp [lowerI, lowerUsing, ht, fit, reg, hr, bind, Except.bind]; rfl⟩
  | jmp d =>
    simp only [admissible, decide_eq_true_eq] at h
    let o := (start C ((k : Int) + d).toNat : Int) - start C k
    have ht : tgt C k d = .ok o := by
      unfold tgt
      dsimp only
      rw [ite_eq_right (by omega)]
    have fit : fits (4 * o) 21 = true := by
      have := start_bound C ((k : Int) + d).toNat
      have := start_bound C k
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
      unfold o
      omega
    exact ⟨[.j o], by simp [lowerI, lowerUsing, ht, fit, bind, Except.bind]; rfl⟩

private theorem check_ok {C : List Instr} (small : (C.map rvLen).sum ≤ 262143)
    {k rest} (tail : C.drop k = rest) (h : check C.length k rest) :
    ∃ P, lowerFrom C k rest = .ok P := by
  induction rest generalizing k with
  | nil => exact ⟨_, rfl⟩
  | cons i rest ih =>
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨b, hb⟩ := admissible_ok small tail h.1
    obtain ⟨p, hp⟩ := ih (k := k+1) (by rw [← List.drop_drop, tail]; rfl) h.2
    exact ⟨b ++ p, by rw [lowerFrom, hb, hp]; rfl⟩

private theorem checked_words {C : List Instr} {n : Nat} (small : n ≤ 262143)
    (ordinary : usesZeroTemp C = false)
    (size : (C.map rvLen).sum = n) (h : check C.length 0 C) :
    ∃ ws, Reloc.words C = .ok ws ∧ ws.length = n + 1 := by
  obtain ⟨P, hp⟩ := check_ok (C := C) (by omega) (List.drop_zero) h
  obtain ⟨pre, he, hl⟩ := (lowerFrom_layout C C 0 P hp).2
  refine ⟨P.map RInstr.encode, ?_, by simp [he, hl, size]⟩
  rw [Reloc.words_eq]
  unfold lower lowerProgram lowerA
  rw [ordinary, hp]
  rfl

private theorem words32_length (ws : List Nat) : (words32 ws).length = ws.length * 4 := by
  unfold words32
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp [le, Nat.add_mul, Nat.add_comm]

private theorem image_ok {C : List Instr} {ws : List Nat}
    (hw : Reloc.words C = .ok ws) (hb : (boot (RAM + 0x800)).length * 4 ≤ 0x800)
    (hh : handler.length * 4 ≤ 0x800) (hp : (words32 ws).length ≤ 0xEC000) :
    ∃ img, image C = .ok img := by
  simp only [image, hw, bind, Except.bind, gt_iff_lt, Nat.not_lt.mpr hb,
    Nat.not_lt.mpr hh, Nat.not_lt.mpr hp, ↓reduceIte]
  exact ⟨_, rfl⟩

/- One kernel computation for this fixed 3390-instruction input, independent of
any future source fed to the seed. The general soundness proof above handles
relocation, encoding length and image admission without expanding the output. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem seed_check : seedCode.length = 3390 ∧ usesZeroTemp seedCode = false ∧
    (seedCode.map rvLen).sum = 5554 ∧ check 3390 0 seedCode = true := by
  decide +kernel

theorem seed_length : seedCode.length = 3390 := seed_check.1
theorem seed_ordinary : usesZeroTemp seedCode = false := seed_check.2.1

theorem seed_words : ∃ ws, Reloc.words seedCode = .ok ws ∧ ws.length = 5555 :=
  checked_words (n := 5554) (by decide) seed_check.2.1 seed_check.2.2.1
    (by rw [seed_length]; exact seed_check.2.2.2)

theorem seed_boot_limits :
    (boot (RAM + 0x800)).length * 4 ≤ 0x800 ∧ handler.length * 4 ≤ 0x800 ∧
    ∃ ws, Reloc.words seedCode = .ok ws ∧ (words32 ws).length ≤ 0xEC000 := by
  obtain ⟨ws, ok, len⟩ := seed_words
  exact ⟨by decide +kernel, by decide +kernel, ws, ok, by rw [words32_length, len]; decide⟩

/-- All rejection paths in the production image builder are excluded. -/
theorem seed_image : ∃ img, image seedCode = .ok img := by
  obtain ⟨hb, hh, ws, hw, hp⟩ := seed_boot_limits
  exact image_ok hw hb hh hp

/-- The actual loaded seed reaches its final ECALL with the same dynamic count
as the Form run. As in `Reloc.fetched_correct`, the caller supplies safety and
initial state correspondence, not a relocation result or a counted trace. -/
theorem seed_fetched_correct {gp N s s' c t mem base}
    (run : StepsF (fetchW (loadImg mem base (assemble seedCode)) base seedCode.length)
      0 s seedCode.length s' c)
    (safe : ReachableSafe seedCode N 0 s) (hr : Rel gp N s t) :
    ∃ ws n P t', Reloc.words seedCode = .ok ws ∧ ws.length = 5555 ∧
      SRun seedCode N 0 s seedCode.length s' c n ∧ Reloc.program seedCode = .ok P ∧
      ws = P.map RInstr.encode ∧ RSteps P 0 t 5554 t' n ∧ Rel gp N s' t' ∧
      fetchR P 5554 = some .ecall := by
  obtain ⟨ws, ok, len⟩ := seed_words
  have ordinary := seed_check.2.1
  generalize seedCode = C at ok ordinary run safe ⊢
  obtain ⟨n, P, t', counted, hp, enc, steps, related, halt⟩ :=
    Reloc.fetched_correct ok run safe hr
  rw [ordinary, len] at steps
  rw [len] at halt
  exact ⟨ws, n, P, t', ok, len, counted, hp, enc, steps, related, halt⟩

end FormLang.Stage2.NativeBootstrap
