import FormLang.Architecture.ServiceResidentIssueWords

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService Sys.KResident

private theorem balanceFits (a : Account) (h : fits a) (q : Option Request) :
    fits ((Admission.decideRow bankLayout a q).balance a) := by
  cases q with
  | none => exact h
  | some q =>
    have terminal : bankLayout.terminal = 2^64 - 1 := by decide
    simp only [Admission.decideRow, terminal]
    split
    · exact h
    · unfold fits at *
      split
      · simp only [Admission.Decision.balance]; omega
      · split <;> simp only [Admission.Decision.balance] <;> omega

theorem Words.delivered {ram f nonce n s t fs x e y k} (p : Words x)
    (d : Controller.Delivery ram f nonce n s t fs x e y k) :
    Words (Controller.complete y e.frame.owner) := by
  apply Words.frame _ (Scheduler.advance_frame _)
  intro i hi
  have row := d.before.pending.rows e.frame (.head _)
  have fit (j) (hj : j < 16) : fits (s j) := d.before.held j hj ▸ p j hj
  unfold Controller.publish
  rw [d.output.bank i hi, (Admission.decision row d.before.held d.post.ledger).2 i]
  split
  · unfold Admission.choose
    rw [d.before.held _ row.owner]
    exact balanceFits _ (fit _ row.owner) _
  · exact fit i hi

#print axioms Words.delivered

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
