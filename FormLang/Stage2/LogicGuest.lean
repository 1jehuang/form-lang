import FormLang.Stage2.LogicGuestRun

/-! The shipped `bootstrap/logic.form`, from its cleaned ASCII source to
the backend's abstract RV64 ECALL. The result is precisely the packed
checker bit, including on rejection. No labels, tactic success, initialized
scratch or machine exit condition are assumed by the execution theorems.

This is not an ELF loader or hardware theorem. A raw frame erases names and
binder bodies. Interpreting its result as the truth of a *particular*
formula additionally needs the correspondence in `LogicCheck.check_sound`. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost AffineGuest LogicCheck

/-- Parse the actual checker and execute it to completion. -/
theorem run_source {w : Frame} {s : MSt} (framed : Framed w) (input : At s.mem base w) :
    ∃ p t, Front.parse text = some p ∧ Exec p s t ∧ At t.mem base w ∧
      t.mem 524287 = (check w).toNat := by
  obtain ⟨_,e,post⟩ := run_frame framed input
  exact ⟨program,_,source_parse,e,post⟩

/-- Any completed run of the parsed source agrees with `LogicCheck.check`. -/
theorem verdict_eq {w : Frame} {s t : MSt} {p : Stmt} (framed : Framed w)
    (input : At s.mem base w) (parsed : Front.parse text = some p) (exec : Exec p s t) :
    t.mem 524287 = (check w).toNat := by
  cases Option.some.inj (source_parse.symm.trans parsed)
  obtain ⟨_,run,_,bit⟩ := run_frame framed input
  exact (congrArg (fun z => z.mem 524287) (run.det exec)).trans bit

/-- The verdict of the actual checker is one exactly on accepted frames. -/
theorem verdict_iff {w : Frame} {s : MSt} (framed : Framed w) (input : At s.mem base w) :
    (∃ p t, Front.parse text = some p ∧ Exec p s t ∧ t.mem 524287 = 1) ↔ check w = true := by
  rw [← Bool.toNat_eq_one]
  constructor
  · rintro ⟨p,t,parsed,exec,out⟩
    exact (verdict_eq framed input parsed exec).symm.trans out
  · intro yes
    obtain ⟨p,t,parsed,exec,_,bit⟩ := run_source framed input
    exact ⟨p,t,parsed,exec,bit.trans yes⟩

open Backend.Rv64

/-- Fixed image only: the emitter's register, literal and control-flow
checks succeed and its relocation path emits these same encodings. -/
theorem emitted : ∃ P, lowerA (compile program) = .ok P ∧
    Reloc.words (compile program) = .ok (P.map RInstr.encode) := by
  -- Evaluate the actual two-pass emitter, which shares the prefix widths.
  -- Evaluating lowerA directly recomputes both prefixes at every branch.
  have valid : (Reloc.program (compile program)).toOption.isSome = true := by decide +kernel
  have mode : usesZeroTemp (compile program) = false := by decide +kernel
  rw [Reloc.program_eq, lowerProgram, mode, ite_eq_right Bool.false_ne_true] at valid
  cases h : lowerA (compile program) with
  | error e => rw [h] at valid; contradiction
  | ok P =>
    refine ⟨P,rfl,?_⟩
    rw [Reloc.words_eq, lower, lowerProgram, mode, ite_eq_right Bool.false_ne_true, h]
    rfl

/-- One lowered image for all framed inputs. `Rel` specifies the initial
register and word-address mapping, not the outcome of running the code. -/
theorem run_rv64 :
    ∃ P pc, lowerA (compile program) = .ok P ∧
      Reloc.words (compile program) = .ok (P.map RInstr.encode) ∧ fetchR P pc = some .ecall ∧
      ∀ {w : Frame} {s : MSt} {gp x}, Framed w → At s.mem base w → Rel gp window s x →
        ∃ y n, RSteps P 0 x pc y n ∧ y.mem (gp + 8 * 524287) = (check w).toNat := by
  obtain ⟨P,ok,words⟩ := emitted
  refine ⟨P,_,ok,words,sim_halt ok,?_⟩
  intro w s gp x framed input rel
  obtain ⟨_,e,_,bit⟩ := run_frame framed input
  obtain ⟨_,_,steps,related,_⟩ := e.rv64 ok rel
  exact ⟨_,_,steps,(related.mem 524287 (by decide)).trans bit⟩

private theorem halt_unique {P a x b y n c z m}
    (h : RSteps P a x b y n) (end1 : fetchR P b = some .ecall)
    (k : RSteps P a x c z m) (end2 : fetchR P c = some .ecall) : y = z := by
  induction h generalizing c z m with
  | refl =>
    cases k with
    | refl => rfl
    | step hf hn _ => cases Option.some.inj (end1.symm.trans hf); contradiction
  | step hf hn _ ih =>
    cases k with
    | refl => cases Option.some.inj (end2.symm.trans hf); contradiction
    | step h g r =>
      cases Option.some.inj (hf.symm.trans h)
      cases Option.some.inj (hn.symm.trans g)
      exact ih end1 r end2

/-- In particular, *any* successful ECALL verdict at the backend level is
sound for the packed algorithm. Neither a specific exit PC nor a step
count needs to be supplied. `emitted` discharges the fixed layout check. -/
theorem rv64_verdict_iff {w : Frame} {s : MSt} {gp x P}
    (framed : Framed w) (input : At s.mem base w) (rel : Rel gp window s x)
    (image : lowerA (compile program) = .ok P) :
    (∃ pc y n, RSteps P 0 x pc y n ∧ fetchR P pc = some .ecall ∧
      y.mem (gp + 8 * 524287) = 1) ↔ check w = true := by
  obtain ⟨_,run,_,bit⟩ := run_frame framed input
  obtain ⟨y,n,steps,related,halt⟩ := run.rv64 image rel
  have written := (related.mem 524287 (by decide)).trans bit
  rw [← Bool.toNat_eq_one, ← written]
  constructor
  · rintro ⟨pc,z,m,other,exit,out⟩
    rw [halt_unique steps halt other exit]
    exact out
  · exact fun yes => ⟨_,y,n,steps,halt,yes⟩

end FormLang.Stage2.LogicGuest
