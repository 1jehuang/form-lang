import FormLang.Backend.Rv64Proof

namespace FormLang.Backend.Rv64
open Isa

private theorem keep27 {b : Basic} {L : List RInstr} (h : lowerB b = .ok L) (s : MSt) :
    (execB b s).regs 27 = s.regs 27 := by
  cases b with
  | li d v => have := (lowerB_li h).1; simp [execB, upd, show 27 ≠ d by omega]
  | add d a z => have := (lowerB_add h).1; simp [execB, upd, show 27 ≠ d by omega]
  | sub d a z => have := (lowerB_sub h).1; simp [execB, upd, show 27 ≠ d by omega]
  | ld d a => have := (lowerB_ld h).1; simp [execB, upd, show 27 ≠ d by omega]
  | st | fence => rfl
  | ldw | stw => cases h

private theorem init27 {gp N s t} (h : Rel gp N s t) : Rel gp N (execB (.li 27 0) s) t := by
  refine ⟨h.gpx, ?_, ?_, h.mem, h.mword, h.room⟩
  · intro r hr; simpa [execB, upd, show r ≠ 27 by omega] using h.reg r hr
  · intro r hr; simpa [execB, upd, show r ≠ 27 by omega] using h.word r hr

private theorem gpLoad {gp N s t d} (h : Rel gp N s t) (hz : s.regs 27 = 0)
    (hs : Safe N (.basic (.ld d 27)) s) (hd : d ≤ 26) :
    Rel gp N (execB (.ld d 27) s) (exec1 (.ld (5+d) GP) t) := by
  have hn : 0 < N := by simpa [Safe, hz] using hs
  have hm := h.mem 0 hn
  simpa [execB, exec1, GP, rd_nz _ (by decide : 3 ≠ 0), h.gpx, hz, ← hm] using h.set hd (h.mword 0 hn)

private theorem gpStore {gp N s t r} (h : Rel gp N s t) (hz : s.regs 27 = 0)
    (hr : r ≤ 26) : Rel gp N (execB (.st 27 r) s) (exec1 (.sd (5+r) GP) t) := by
  refine ⟨h.gpx, h.reg, h.word, ?_, ?_, h.room⟩
  · intro a ha; by_cases e : a = 0
    · subst a; simp [exec1, execB, upd, GP, rd_nz _ (by decide : 3 ≠ 0), h.gpx, h.rd hr, hz]
    · simp [exec1, execB, upd, GP, rd_nz _ (by decide : 3 ≠ 0), h.gpx, hz, e,
        show 8*a ≠ 0 by omega, h.mem a ha]
  · intro a ha; by_cases e : a = 0 <;> simp [execB, upd, hz, e, h.word r hr, h.mword a ha]

private theorem simZeroB {gp N s t k k' b L} (hl : lowerZeroB k b = .ok (k', L))
    (h : Rel gp N s t) (hz : k = true → s.regs 27 = 0) (hs : Safe N (.basic b) s) :
    Rel gp N (execB b s) (execL L t) ∧ (k' = true → (execB b s).regs 27 = 0) ∧
    ∀ i ∈ L, isSeq i = true := by
  unfold lowerZeroB at hl
  split at hl
  · cases hl; exact ⟨init27 h, by simp [execB, upd], by simp⟩
  · rename_i d
    by_cases hd : d ≤ 26 <;> cases k <;> simp (disch := omega) [reg, hd, bind, Except.bind, pure, Except.pure] at hl
    obtain ⟨_, rfl⟩ := hl
    exact ⟨gpLoad h (hz rfl) hs hd, by simp [execB, upd, show 27 ≠ d by omega, hz rfl], by simp [isSeq]⟩
  · rename_i r
    by_cases hr : r ≤ 26 <;> cases k <;> simp (disch := omega) [reg, hr, bind, Except.bind, pure, Except.pure] at hl
    obtain ⟨_, rfl⟩ := hl
    exact ⟨gpStore h (hz rfl) hr, fun _ => hz rfl, by simp [isSeq]⟩
  · obtain ⟨chunk, hb, hh⟩ := bind_ok hl
    cases hh
    exact ⟨(sim_basic hb h hs).1, fun hk => (keep27 hb s).trans (hz hk), (sim_basic hb h hs).2⟩

private theorem zeroLayout {gp N : Nat} (C : List Instr) (pre : List Instr) {k P s s' c n t}
    (hl : lowerZeroFrom k C = .ok P)
    (run : SRun (pre ++ C) N pre.length s (pre ++ C).length s' c n)
    (h : Rel gp N s t) (hz : k = true → s.regs 27 = 0) :
    ∃ body, P = body ++ [.ecall] ∧ Rel gp N s' (execL body t) ∧ ∀ i ∈ body, isSeq i = true := by
  induction C generalizing pre k P s c n t with
  | nil =>
    simp only [List.append_nil] at run
    cases run with
    | refl => cases hl; exact ⟨[], rfl, h, by simp⟩
    | step hf _ _ _ => simp [fetch] at hf
  | cons i rest ih =>
    cases i with
    | bz | jmp => cases hl
    | basic b =>
      obtain ⟨⟨k1, chunk⟩, hb, hh⟩ := bind_ok hl
      obtain ⟨tail, ht, hh⟩ := bind_ok hh
      cases hh
      generalize hpc : (pre.length : Int) = pc at run
      generalize hend : (((pre ++ Instr.basic b :: rest).length : Nat) : Int) = pend at run
      cases run with
      | refl => simp at hend; omega
      | step hf hi hs more =>
        subst pc; subst pend
        simp [fetch] at hf
        subst_vars
        simp only [stepI, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        obtain ⟨hr, hk, hseq⟩ := simZeroB hb h hz hs
        obtain ⟨body, htail, hr', hseq'⟩ := ih (pre ++ [.basic b]) ht (by simpa using more) hr hk
        exact ⟨chunk ++ body, by simp [htail], by rwa [execL_append], fun i hi => (List.mem_append.mp hi).elim (hseq i) (hseq' i)⟩

/-- Accepted zero-temporary programs execute every emitted instruction before the final
`ecall` exactly once. `Rel` covers the represented registers and the entire memory window. -/
theorem lowerProgram_zero_correct {C P gp N s s' c n t} (hz : usesZeroTemp C = true)
    (hp : lowerProgram C = .ok P) (run : SRun C N 0 s C.length s' c n) (hr : Rel gp N s t) :
    Steps C 0 s C.length s' c ∧ ∃ t', RSteps P 0 t (P.length - 1 : Nat) t' (P.length - 1) ∧
      Rel gp N s' t' ∧ fetchR P (P.length - 1 : Nat) = some .ecall := by
  simp [lowerProgram, hz] at hp
  obtain ⟨body, rfl, h, seq⟩ := zeroLayout C [] hp (by simpa using run) hr (by simp)
  have r := run_seq (body ++ [.ecall]) [.ecall] body [] t (by simp) seq
  exact ⟨run.toSteps, _, by simpa using r, h, by simp [fetchR]⟩

/-- Ordinary lowering retains its branch-sensitive dynamic count, not its image size. -/
theorem lowerProgram_ordinary_correct {C P gp N s s' c n t} (hz : usesZeroTemp C = false)
    (hp : lowerProgram C = .ok P) (run : SRun C N 0 s C.length s' c n) (hr : Rel gp N s t) :
    Steps C 0 s C.length s' c ∧ ∃ t', RSteps P 0 t (start C C.length) t' n ∧
      Rel gp N s' t' ∧ fetchR P (start C C.length) = some .ecall :=
  lowerA_correct (by simpa [lowerProgram, hz] using hp) run hr

end FormLang.Backend.Rv64
