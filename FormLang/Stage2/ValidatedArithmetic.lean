import FormLang.Stage2.ValidatedLexer
import FormLang.Stage2.SafeLink

/-! RV64 arithmetic obligations of the streaming validator, including the bound
on pending statements needed for the next input character. -/
namespace FormLang.Stage2.Validated
open Isa Front SelfHost.Stage1 Program SafeLink
open Backend.Rv64 (Safe)

/-- The canonicality decision tree only writes literals and differences. -/
private def testsOnly : Stmt → Bool
  | .basic (.li ..) | .basic (.sub ..) => true
  | .seq a b | .ifz _ a b => testsOnly a && testsOnly b
  | _ => false

private theorem tests_ok (b : Stmt) (s : MSt) (h : testsOnly b = true) : OK b s := by
  induction b generalizing s with
  | basic i => cases i <;> simp [testsOnly,OK,Safe] at *
  | seq a b ha hb =>
    simp [testsOnly] at h
    exact ⟨ha s h.1,hb _ h.2⟩
  | ifz r a b ha hb =>
    simp [testsOnly] at h
    simp only [OK]; split
    · exact ha s h.1
    · exact hb s h.2
  | _ => simp [testsOnly] at h

-- Use the emitted test tree rather than normalizing the Sys generator.
open Lean in
local macro "canonical%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.SysCanonical 0 ++
    (`FormLang.Stage2.SysCanonical ++ n.getId)))

private theorem record_ok (s : MSt) : OK record.stmt s := by
  unfold record; dsimp only
  rw [show Sys.gen SysCanonical.check = (canonical% Test.code) (canonical% record) from
    SysCodegen.emits_gen ((canonical% Test.emits) (canonical% record)) 16]
  apply tests_ok
  decide

private theorem record_six (s : MSt) : (lrun record.stmt s).regs 6 = s.regs 6 := by
  unfold record; dsimp only; rw [SysCanonical.check_run]; rfl

attribute [local simp] Program.seq branch Program.li add sub fail nop Stmt.skip lrun execB OK Safe

private theorem ite_six (p : Prop) [Decidable p] (a b : MSt) :
    (if p then a else b).regs 6 = if p then a.regs 6 else b.regs 6 := by split <;> rfl

private theorem flush_ok {s q a} (d : Data s q a) (ok : q ≠ .bad) :
    OK Program.flush.stmt s ∧ (lrun Program.flush.stmt s).regs 6 = s.regs 6 := by
  have m : s.regs 7 ≤ 8 := by
    have h := d.rep
    cases q <;> simp [Rep] at h ok <;> omega
  have v : s.regs 4 < 18446744073709551616 := d.value ▸ d.small
  have inc : s.regs 7 + 1 < 18446744073709551616 := by omega
  simp [Program.flush,numeric,header,field,Program.copy,last,record_ok,record_six,
    ite_six,d.zero,d.one,v,inc]

theorem finish_ok {s q a} (d : Data s q a) (ok : q ≠ .bad) : OK finish.stmt s := by
  simp [finish,(flush_ok d ok).1]

private theorem keyword_ok (k : Kw) (s : MSt) (o : s.regs 8 = 1) (hn : s.regs 6 < 2^64 - 1) :
    OK (keyword k).stmt s ∧ (lrun (keyword k).stmt s).regs 6 ≤ s.regs 6 + 1 := by
  have inc : s.regs 6 + 1 < 18446744073709551616 := by omega
  by_cases mode : s.regs 7 = 0
  · by_cases none : s.regs 6 = 0
    · simp [keyword,mode,none]
    · cases k <;> simp [keyword,mode,none,takeKw,o,inc] <;> omega
  · simp [keyword,mode]

private theorem chain_ok (ks : List Kw) (s : MSt) (o : s.regs 8 = 1)
    (hc : s.regs 3 < 2^32) (hn : s.regs 6 < 2^64 - 1) :
    OK (chain ks).stmt s ∧ (lrun (chain ks).stmt s).regs 6 ≤ s.regs 6 + 1 := by
  induction ks generalizing s with
  | nil => simp [chain]
  | cons k ks ih =>
    let t := lrun (Program.eqTest k.code).stmt s
    have test : OK (Program.eqTest k.code).stmt s := by
      have hk : k.code < 256 := by cases k <;> decide
      simp [Program.eqTest]; omega
    simp only [chain,Program.seq,branch,OK,lrun,test,true_and]
    split
    · exact keyword_ok k t o hn
    · exact ih t o hc hn

private theorem checked_ok (s : MSt) (hd : isDigit (s.regs 3)) :
    OK checkedDigit.stmt s ∧ (lrun checkedDigit.stmt s).regs 6 ≤ s.regs 6 + 1 := by
  simp [isDigit] at hd
  by_cases le : s.regs 3 ≤ 53 <;>
    simp [checkedDigit,Nat.sub_eq_zero_iff_le,le,Program.digit,ite_six] <;>
    intro h <;> omega

private theorem separator_ok {s q a} (d : Data s q a) (ok : q ≠ .bad)
    (hc : s.regs 3 < 2^32) (hn : s.regs 6 < 2^64 - 1) :
    let b := Program.seq Program.flush (branch 23 (chain allKw) nop)
    OK b.stmt s ∧ (lrun b.stmt s).regs 6 ≤ s.regs 6 + 1 := by
  obtain ⟨sf,six⟩ := flush_ok d ok
  obtain ⟨_,_,three,dt⟩ := flush_spec s q a d ok
  simp only [Program.seq,branch,OK,lrun,sf,true_and]
  generalize lrun Program.flush.stmt s = t at six three dt ⊢
  rw [← six] at hn ⊢
  split
  · exact chain_ok allKw t dt.one (three ▸ hc) hn
  · simp

theorem character_ok {s q a} (d : Data s q a) (ok : q ≠ .bad)
    (hc : s.regs 3 < 2^32) (hn : s.regs 6 < 2^64 - 1) :
    OK character.stmt s ∧ (lrun character.stmt s).regs 6 ≤ s.regs 6 + 1 := by
  let t := lrun digitTest.stmt s
  have dt : Data t q a := ⟨d.rep.frame rfl rfl rfl rfl rfl rfl rfl,d.zero,d.one,d.value,d.flag,d.small⟩
  have test : t.regs 9 = 0 ↔ isDigit (s.regs 3) := by simp [t,digitTest,isDigit]; omega
  have safe : OK digitTest.stmt s := by simp [digitTest]; omega
  simp only [character,Program.seq,branch,OK,lrun,safe,true_and]
  split
  · exact checked_ok t (test.mp ‹_›)
  · exact separator_ok dt ok hc hn

end FormLang.Stage2.Validated
