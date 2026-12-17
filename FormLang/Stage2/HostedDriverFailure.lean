import FormLang.Stage2.HostedDriverConclusion
import FormLang.Stage2.HostedDriverErrorTable

/-!
# Transport the actual stderr inputs to the failure cut

Error 98 is deliberately absent from the table. The range proved at
both return gates rules it out. Only 60 and 61 can dereference a theorem
name. In particular, a file refusal cannot use stale proof cursors.
-/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)
open HostPath (Parts)
open HostPort (Bounded Fits)
open ProofGate (From Files)
open HostedCompile (Finished PendingAudit Transaction FileCall FileRun Invoked)
open HostedCompile.Resolve (DriverWord)
open HostedFile (ReadReplies WriteReplies)
open Entry (header Ready)

variable {j : Build} {x s t : St} {k : Transfer} {z : HostedCompile.St} {f : HostedFile.St}
  {es fs gs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {file : Bytes}


def Blame (k : Transfer) := k.result 75 = 60 ∨ k.result 75 = 61 →
  Reporting.Buffer k.result (k.result 12010) (k.result 12011) ∧ 12014 < k.result 12010

namespace Launch
variable {m : Mem} (h : Launch j x s) (frame : ∀ i, DriverWord i → m i = header s i)
include h frame

theorem errorText {id : Nat} (sel : (21 ≤ id ∧ id ≤ 97) ∨ id = 99 ∨ id = 140) :
    LogLiteral m id := by
  obtain ⟨t,idx,parsed⟩ := h.indexed
  apply (idx.error sel).transfer (by omega)
  intro i region
  have cell : DriverWord i := by unfold DriverWord; omega
  rw [frame i cell,header,compile_frame _ _ _ (.inr (by omega)) (by omega)]
  exact parsed.frame _ (by omega) (by omega)

theorem punctuation : m 3000 = 10 ∧ m 3001 = 32 := by
  obtain ⟨_,_,parsed⟩ := h.indexed
  have keep (i : Nat) (lo : 3000 ≤ i) (hi : i ≤ 3001) : m i = s.mem i := by
    rw [frame i (by unfold DriverWord; omega),header]
    exact compile_frame _ _ _ (.inr (by omega)) (by omega)
  rw [keep 3000 (by decide) (by decide),keep 3001 (by decide) (by decide)]
  exact ⟨parsed.stores.2.1,parsed.stores.2.2.1⟩

end Launch

namespace HandOff
variable (h : HandOff j x k) (bad : ¬k.Passed)
include h bad

theorem failureFrame : ∀ i, DriverWord i → k.final.mem i = header k.caller i := by
  by_cases yes : k.result 75 = 0
  · have no : k.reply 50005 ≠ 1 := fun pass => bad ⟨yes,pass⟩
    simp only [Transfer.final,finish,yes,no,ite_true,ite_false]
    exact h.frame yes
  simp only [Transfer.final,finish,yes,ite_false]
  exact h.compileFrame

theorem errorText {id : Nat} (sel : (21 ≤ id ∧ id ≤ 97) ∨ id = 99 ∨ id = 140) :
    LogLiteral k.final.mem id := h.launch.errorText (h.failureFrame bad) sel

theorem punctuation : k.final.mem 3000 = 10 ∧ k.final.mem 3001 = 32 :=
  h.launch.punctuation (h.failureFrame bad)

omit h in
theorem name (blame : Blame k) (named : k.final.regs R.err = 60 ∨ k.final.regs R.err = 61) :
    Reporting.Buffer k.final.mem (k.final.mem 12010) (k.final.mem 12011) ∧
      12014 < k.final.mem 12010 := by
  by_cases yes : k.result 75 = 0
  · have no : k.reply 50005 ≠ 1 := fun pass => bad ⟨yes,pass⟩
    simp only [Transfer.final,finish,yes,no,ite_true,ite_false] at named
    exact False.elim ((show ¬(63 = (60 : Nat) ∨ 63 = 61) by decide) named)
  simp only [Transfer.final,finish,yes,ite_false] at named ⊢
  exact blame named

theorem stderr (blame : Blame k) : Diagnostic.Inputs k.final := by
  have range := h.refused bad
  obtain ⟨nl,sp⟩ := h.punctuation bad
  refine ⟨h.errorText bad (by omega),nl,?_,fun _ => sp,fun n => (name bad blame n).1,?_⟩
  · intro _; apply h.errorText bad; split <;> decide
  intro n i _
  have := (name bad blame n).2
  unfold LogStable
  omega

end HandOff

end FormLang.Stage2.HostedDriver
