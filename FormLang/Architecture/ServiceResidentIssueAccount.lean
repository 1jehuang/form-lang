import FormLang.Architecture.ServiceResidentIssueSequence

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

/-- Controller instructions in the fixed 64-bit resident projection. -/
theorem Sweep.price {ram f nonce last x cs es z xs ops a k}
    (s : Sweep ram f nonce last x cs es z xs ops a k) :
    Packet.Each (At ram f nonce) es xs ∧
    cs.map Call.owner = es.map (fun e => e.frame.owner) ∧
    a = Scheduler.cost (cs ++ [last]) + 1 + 18*cs.length + Packet.bill es + bill es xs := by
  induction s with
  | idle _ _ =>
    refine ⟨.nil, rfl, ?_⟩
    simp [Scheduler.cost, Packet.bill, bill] <;> omega
  | hit _ _ owner _ live _ _ ih =>
    refine ⟨.cons live ih.1, ?_, ?_⟩
    · rw [List.map_cons, List.map_cons, owner, ih.2.1]
    · rw [List.cons_append, Scheduler.cost_cons, List.length_cons, ih.2.2,
          elapsed, ticks, current, bill]
      simp only [Packet.bill, List.map_cons, List.sum_cons]
      omega

theorem append {P : XSt → Entry → Prop} {es xs} (a : Packet.Each P es xs)
    (ds : List Entry) (ys : List XSt) :
    bill (es++ds) (xs++ys) = bill es xs + bill ds ys := by
  induction a with
  | nil => simp [bill]
  | cons _ _ ih => rw [List.cons_append, List.cons_append, bill, ih, bill, Nat.add_assoc]

#print axioms Sweep.price
#print axioms append

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
