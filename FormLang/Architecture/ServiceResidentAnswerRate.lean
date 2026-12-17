import FormLang.Architecture.ServiceResidentAnswerDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Pre-wire answer instructions in the fixed 64-bit resident projection. -/
def cost (e : Entry) := delay e.response + 681

def bill (es : List Entry) := (es.map cost).sum

theorem bounds (es : List Entry) : 681*es.length ≤ bill es ∧ bill es ≤ 690*es.length := by
  induction es with
  | nil => simp [bill]
  | cons e es ih =>
    have guard : delay e.response ≤ 9 := by cases e.response <;> simp [delay]
    rw [List.length_cons, show bill (e::es) = delay e.response + 681 + bill es by rfl]
    omega

/-- Add the answer charge to the same ordered service result, excluding wire
instructions. This is not a hardware timing or C reachability claim. -/
theorem invoice {ram origin f h b bs t u n st j y v z rs xs a k}
    (r : Issue.Result ram origin f h b bs t u n st j y v z rs xs a k) :
    a+k+bill t.entries = Gate.price rs + Packet.bill t.entries + Issue.bill t.entries xs +
      ((t.entries.filterMap ServiceResidentCalls.work).map ServiceResident.price).sum + bill t.entries ∧
    1033*(b::bs).length+k ≤ a+k+bill t.entries ∧
    a+k+bill t.entries ≤ 13975*(b::bs).length+k := by
  constructor
  · rw [r.control.1, r.service.1]
  have count := congrArg List.length r.owners
  simp only [List.length_map] at count
  have rep := r.path.rounds.report (by decide)
  have service := rep.service
  have hits := rep.hits
  have scans := rep.scans
  simp only [List.length_map] at service scans
  have control := r.control.2
  have answer := bounds t.entries
  omega

#print axioms bounds
#print axioms invoice

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
