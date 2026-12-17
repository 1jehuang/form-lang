import FormLang.Architecture.ServiceResidentRenewCycle

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Transmit (Slot)

/-- The exact device operations after the final drain. The first read is
an idle operation, unlike the bounded high byte. -/
def farewell (count : Nat) : List Traffic.Op :=
  .idle 0 :: .rx 0 :: Traffic.send (Sys.KResident.done count)

/-- A layout for a nonempty suffix, anchored at the final, not merely
some earlier, occurrence. Skips always precede an exchange. -/
inductive Ending (nonce : Nat) : List Traffic.Op → List Entry → List XSt → Prop where
  | last (x : XSt) (e : Entry) : Ending nonce
      (Traffic.send (e.bytes nonce) ++ (Traffic.receive (e.ack nonce) ++
        (Traffic.advance e.number ++ farewell e.number))) [e] [x]
  | skip (pre) {ops es xs} : Ending nonce ops es xs → Ending nonce (pre ++ ops) es xs
  | row {x : XSt} {e : Entry} {ops es xs} :
      (Advance.remaining x e = 0 → ∃ rest, ops = Traffic.advance e.number ++ rest) →
      Ending nonce ops es xs → Ending nonce
        (Traffic.send (e.bytes nonce) ++ (Traffic.receive (e.ack nonce) ++ ops)) (e::es) (x::xs)

/-- Anchor the *same slot* to the end of the successful traffic schedule. -/
def Ended (nonce : Nat) (ops : List Traffic.Op) (es : List Entry) (slots : List Slot) :=
  ∃ (i : Nat), ∃ e a, es[i]? = some e ∧ slots[i]? = some a ∧ es.drop (i+1) = [] ∧
    ops = a.ops nonce e ++ Traffic.advance e.number ++ farewell e.number

#print axioms Ending
#print axioms Ended

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
