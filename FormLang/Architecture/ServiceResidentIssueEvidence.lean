import FormLang.Architecture.ServiceResidentIssueTurns
import FormLang.Architecture.ServiceResidentIssueOccurrence
import FormLang.Architecture.ServiceResidentIssueExterior

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KReady.Progress (Drain drain_play maskFlag)
open Controller (Live intake load Measured receipts Terminal)

private theorem Sweep.issued {ram f nonce last x cs es z xs ops a k origin}
    (s : Sweep ram f nonce last x cs es z xs ops a k) (keep : Kept origin x) :
    ∀ e ∈ es, ServiceResident.Cleanup.Issued ram f nonce e := by
  induction s with
  | idle => simp
  | hit _ pick _ _ _ d _ ih =>
    obtain ⟨v, j, delivery⟩ := d.projected
    refine List.forall_mem_cons.mpr ⟨?_, ih (keep.after pick d)⟩
    have price := (ServiceResident.delivery_price delivery).1
    rw [price] at delivery
    exact ⟨_, _, _, _, _, v, delivery, keep.text.move (ServiceResidentWipe.Scrub.scheduled pick.frame)⟩

private theorem Trace.evidence {ram f h origin s x bs rs es z xs ops a k}
    (d : Trace ram f h origin s x bs rs es z xs ops a k) (keep : Kept origin x) :
    Packet.Each (Occurrence ram f h.nonce) es xs ∧ Outer.Keeps x z ∧
      ServiceResident.Cleanup.Chain ram f h.nonce es z := by
  induction d with
  | stop => exact ⟨.nil, fun _ _ => rfl, keep.text, by simp⟩
  | turn t _ ih =>
    have start := keep.intake t.valid t.cursor t.before
    have frame := Outer.received t.valid t.cursor t.before.pending
    obtain ⟨occ, outer, chain⟩ := ih t.path.kept
    exact ⟨(t.path.steps.occurrences start).append occ,
      frame.trans (t.path.steps.exterior.trans outer), chain.text,
      List.forall_mem_append.mpr ⟨t.path.steps.issued start, chain.issued⟩⟩

/-- Ordered hits and cleanup evidence at the actual final resident CPU. -/
theorem Completion.evidence {ram f h origin x b bs es u z rs xs a k}
    (d : Completion ram f h origin x b bs es u z rs xs a k) (keep : Kept origin x) :
    Packet.Each (Occurrence ram f h.nonce) es xs ∧ Outer.Keeps x z ∧
      ServiceResident.Cleanup.Chain ram f h.nonce es z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _, _, front, back⟩ := d.path
  obtain ⟨occ, outer, chain⟩ := back.steps.evidence front.kept
  exact ⟨(front.steps.occurrences keep).append occ, front.steps.exterior.trans outer,
    chain.text, List.forall_mem_append.mpr ⟨front.steps.issued keep, chain.issued⟩⟩

#print axioms Completion.evidence

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
