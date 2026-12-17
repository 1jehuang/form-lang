import FormLang.Architecture.ServiceResidentIssueTurns
import FormLang.Architecture.ServiceResidentIssueAccount
import FormLang.Architecture.ServiceResidentIssueRate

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
private def Priced (ram : Bytes) (f : Controller.Inputs) (nonce : Nat)
    (rs : List Round) (es : List Entry) (xs : List XSt) (a : Nat) : Prop :=
  Packet.Each (At ram f nonce) es xs ∧
  (rs.flatMap Round.hits).map Call.owner = es.map (fun e => e.frame.owner) ∧
  a = Gate.price rs + Packet.bill es + bill es xs

private theorem prependPrice {ram f nonce x y es xs ops a k rs ds ys c} {r : Round}
    (s : Sweep ram f nonce r.last x r.hits es y xs ops a k)
    (tail : Priced ram f nonce rs ds ys c) :
    Priced ram f nonce (r::rs) (es++ds) (xs++ys) (a+c) := by
  obtain ⟨each, owners, cost⟩ := s.price
  obtain ⟨rest, order, total⟩ := tail
  refine ⟨each.append rest, ?_, ?_⟩
  · rw [List.flatMap_cons, List.map_append, List.map_append, owners, order]
  · rw [Gate.more, Gate.one, Packet.bill_append, Issue.append each, cost, total]
    omega

private theorem tracePrice {ram f h origin s x bs rs es z xs ops a k}
    (t : Trace ram f h origin s x bs rs es z xs ops a k) :
    Priced ram f h.nonce rs es xs a := by
  induction t with
  | stop _ _ => exact ⟨.nil, rfl, rfl⟩
  | turn head _ ih => exact prependPrice head.path.steps ih

/-- Exact instruction accounting in the fixed 64-bit resident projection. -/
theorem Completion.price {ram f h origin x b bs es u z rs xs a k}
    (d : Completion ram f h origin x b bs es u z rs xs a k) :
    Packet.Each (At ram f h.nonce) es xs ∧
    (rs.flatMap Round.hits).map Call.owner = es.map (fun e => e.frame.owner) ∧
    a = Gate.price rs + Packet.bill es + bill es xs ∧
    352*(b::bs).length ≤ a ∧ a ≤ 2935*(b::bs).length := by
  have exactPrice : Priced ram f h.nonce rs es xs a := by
    obtain ⟨r, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, _, first, rest⟩ := d.path
    exact prependPrice (r := r) first.steps (tracePrice rest.steps)
  obtain ⟨each, owners, cost⟩ := exactPrice
  refine ⟨each, owners, cost, ?_⟩
  rw [cost]
  simpa only [List.length_map] using Issue.rate d.rounds owners each

#print axioms Completion.price

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
