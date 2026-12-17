import FormLang.Architecture.ServiceResidentNotifyDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Transmit (Slot)

/-- A terminal row is followed immediately by the transmission of its
own sequence number. Keep the input schedule and both occurrence indices. -/
inductive Layout (nonce : Nat) : List Traffic.Op → List Entry → List XSt → Prop where
  | stop (tail) : Layout nonce tail [] []
  | skip (pre) {ops es xs} : Layout nonce ops es xs → Layout nonce (pre ++ ops) es xs
  | row {x : XSt} {e : Entry} {ops es xs} :
      (Advance.remaining x e = 0 → ∃ rest, ops = Traffic.advance e.number ++ rest) →
      Layout nonce ops es xs → Layout nonce
        (Traffic.send (e.bytes nonce) ++ (Traffic.receive (e.ack nonce) ++ ops)) (e::es) (x::xs)

/-- The proof records the real suffix immediately after the ACK; retaining
it lets the next reader continue on the very same tape. -/
structure Due (nonce : Nat) (st : Status) (j : Nat) (ops : List Traffic.Op)
    (e : Entry) (a : Slot) (k : Nat) : Prop where
  send : Traffic.Walk st a.afterACK (Traffic.advance e.number) k true (Traffic.advance e.number)
  rest : ∃ tail, ops = a.ops nonce e ++ Traffic.advance e.number ++ tail ∧
    Traffic.Walk st k tail j true tail

inductive Aligned (nonce : Nat) (st : Status) (j : Nat) (ops : List Traffic.Op) :
    List Entry → List XSt → List Slot → Prop where
  | nil : Aligned nonce st j ops [] [] []
  | cons {e es x xs a slots} :
      (Advance.remaining x e = 0 → ∃ k, Due nonce st j ops e a k) →
      Aligned nonce st j ops es xs slots → Aligned nonce st j ops (e::es) (x::xs) (a::slots)

#print axioms Layout
#print axioms Due
#print axioms Aligned

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
