import FormLang.Stage2.AffineGuestLoops

/-! The parsed `bootstrap/affine.form` terminates and writes exactly the
`AffineCheck.checkFrame` bit. Entry requires the bounded ABI frame at word
524288, not zeros in the verdict, scratch space or any registers. The RV64
corollary concerns the backend's abstract `RSteps`, not loading an ELF. -/
namespace FormLang.Stage2.AffineGuest
open Isa SelfHost SelfHost.Stage1 AffineCheck

private theorem run_points {f n v s} (bounds : Frame.Bounded f) (hn : n ≤ 28)
    (h : Control f n v s) :
    ∃ t, Exec (.whilenz 3 pointBody) s t ∧ At t.mem 524288 f.words ∧ t.regs 4 ≤ v ∧
      (t.regs 4 = 1 ↔ (∀ k < n, run f.code (point k) f.out = rhs f.terms (point k)) ∧ v = 1) := by
  induction n generalizing v s with
  | zero =>
    obtain ⟨_,_,r3,r4,input⟩ := h
    exact ⟨s, .stop r3, input, Nat.le_of_eq r4, by simp [r4]⟩
  | succ n ih =>
    obtain ⟨_, body, next⟩ := run_point bounds hn h
    obtain ⟨_, loop, saved, le, ok⟩ := ih (by omega) next
    refine ⟨_, .more (by simp [h.2.2.1]) body loop, saved, ?_, ?_⟩
    · split at le <;> omega
    · rw [ok, Nat.forall_lt_succ_right, and_assoc]
      split <;> simp_all only [true_and, false_and, Nat.zero_ne_one]

/-- Total execution on the entire bounded ABI, including false claims.
The frame survives all 28 passes and the scratch area may start dirty. -/
theorem run_frame {f : Frame} {s : MSt} (bounds : f.Bounded) (input : At s.mem 524288 f.words) :
    ∃ t, Exec program s t ∧ At t.mem 524288 f.words ∧ t.mem 524287 = (checkFrame f.words).toNat := by
  have start : ∃ u, Exec (li 1 1 ⨾ li 2 0 ⨾ li 3 28 ⨾ li 4 1) s u ∧ Control f 28 1 u := by
    apply wp_exec
    simp [wp, li, ready, act, execB, Control, input]
  obtain ⟨_, init, ctl⟩ := start
  obtain ⟨u, loop, saved, le, ok⟩ := run_points bounds (by decide) ctl
  have decoded := (decodeFrame_iff f.words f).mpr ⟨bounds, rfl⟩
  have bit : u.regs 4 = (checkFrame f.words).toNat := by
    have agree : u.regs 4 = 1 ↔ checkFrame f.words = true := by
      rw [ok, and_iff_left rfl, checkFrame, decoded]
      exact (check_points_iff ..).symm
    cases e : checkFrame f.words
    · rw [e] at agree; simp at agree; simp; omega
    · exact agree.mpr e
  have finish : ∃ t, Exec (li 20 524287 ⨾ stI 20 4) u t ∧ At t.mem 524288 f.words ∧
      t.mem 524287 = (checkFrame f.words).toNat := by
    apply wp_exec
    simp [wp, li, stI, ready, window, act, execB, bit]
    exact At_upd_out saved (.inl (by decide))
  obtain ⟨_, store, post⟩ := finish
  exact ⟨_, init.join (.seq loop store), post⟩

/-- Bind both byte-level parsing of the checker and structural decoding of
its input to the same terminating run. No result of that run is assumed. -/
theorem run_source {ws f s} (decoded : decodeFrame ws = some f) (input : At s.mem 524288 ws) :
    ∃ p t, Front.parse text = some p ∧ Exec p s t ∧ At t.mem 524288 ws ∧
      t.mem 524287 = (checkFrame ws).toNat := by
  obtain ⟨bounds,rfl⟩ := (decodeFrame_iff ws f).mp decoded
  obtain ⟨_, e, result⟩ := run_frame bounds input
  exact ⟨program, _, source_parse, e, result⟩

/-- An execution of the actual source reports one exactly on accepted frames. -/
theorem verdict_iff {f : Frame} {s : MSt} (bounds : f.Bounded) (input : At s.mem 524288 f.words) :
    (∃ p t, Front.parse text = some p ∧ Exec p s t ∧ t.mem 524287 = 1) ↔
      checkFrame f.words = true := by
  obtain ⟨t,e,_,bit⟩ := run_frame bounds input
  rw [← Bool.toNat_eq_one, ← bit]
  constructor
  · rintro ⟨p,u,parse,exec,out⟩
    cases Option.some.inj (source_parse.symm.trans parse)
    exact (congrArg (fun z => z.mem 524287) (e.det exec)).symm.trans out
  · exact fun out => ⟨program,t,source_parse,e,out⟩

open Backend.Rv64

-- A fixed code-layout check, independent of every input, proves that all
-- register, literal and control-flow checks of the existing emitter pass.
private theorem emitted : ∃ P, lowerA (compile program) = .ok P ∧
    Reloc.words (compile program) = .ok (P.map RInstr.encode) := by
  have valid : (lowerA (compile program)).toOption.isSome = true := by decide +kernel
  have mode : usesZeroTemp (compile program) = false := by decide +kernel
  cases h : lowerA (compile program) with
  | error e => rw [h] at valid; contradiction
  | ok P =>
    refine ⟨P, rfl, ?_⟩
    rw [Reloc.words_eq, lower, lowerProgram, mode, ite_eq_right Bool.false_ne_true, h]
    rfl

/-- One lowered image works for all suitably represented initial states.
`Rel` fixes the GP mapping and word ranges, not any execution outcomes.
The verdict at the translated byte address is exactly the requested bit. -/
theorem run_rv64 :
    ∃ P pc, lowerA (compile program) = .ok P ∧
      Reloc.words (compile program) = .ok (P.map RInstr.encode) ∧ fetchR P pc = some .ecall ∧
      ∀ {f : Frame} {s : MSt} {gp x}, f.Bounded → At s.mem 524288 f.words → Rel gp window s x →
        ∃ y n, RSteps P 0 x pc y n ∧ y.mem (gp + 8 * 524287) = (checkFrame f.words).toNat := by
  obtain ⟨P,ok,words⟩ := emitted
  refine ⟨P,_,ok,words,sim_halt ok,?_⟩
  intro f s gp x bounds input rel
  obtain ⟨_,e,_,bit⟩ := run_frame bounds input
  obtain ⟨_,_,steps,related,_⟩ := e.rv64 ok rel
  exact ⟨_,_,steps,(related.mem 524287 (by decide)).trans bit⟩

end FormLang.Stage2.AffineGuest
