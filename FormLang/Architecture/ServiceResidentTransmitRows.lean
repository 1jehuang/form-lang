import FormLang.Architecture.ServiceResidentTransmitSent
import FormLang.Architecture.ServiceResidentTransmitLayout
import FormLang.Architecture.ServiceResidentTransmitTimed
import FormLang.Architecture.ServiceResidentTransmitSum

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Zip hits, clients and physical UART intervals in chronological order.
An owner may occur more than once and need not have the same bank or CPU. -/
inductive Rows (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat)
    (st : Status) (j : Nat) (ops : List Traffic.Op) :
    List Entry → List XSt → List Slot → Prop where
  | nil : Rows ram f nonce st j ops [] [] []
  | cons {x e a v bank fs t es xs slots} : Sent ram f nonce st j ops x e a v bank fs t →
    Rows ram f nonce st j ops es xs slots → Rows ram f nonce st j ops (e::es) (x::xs) (a::slots)

theorem rows {ram f nonce st j ops i es xs slots}
    (p : Packet.Each (fun x e => Answer.Verified ram f nonce x e ∧ Ports x) es xs)
    (w : Timed nonce st j ops i es slots) : Rows ram f nonce st j ops es xs slots := by
  induction w generalizing xs with
  | nil => cases p; exact .nil
  | cons _ valid _ ih =>
    cases p with
    | cons a tail =>
      obtain ⟨v,bank,fs,s⟩ := source a.1 a.2
      obtain ⟨t,tx⟩ := s.send valid
      exact .cons tx (ih tail)

/-- No independent schedule subdivision is supplied by the caller. -/
theorem scheduled {ram cpu plan x ie st d irq q v replies h b y inputs bs t u n j last rs xs a k}
    (r : Issue.Result ram x inputs h b bs t u n st j y v last rs xs a k)
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (.active v,replies))
    (stop : Relay.Terminal (.active v)) (pick : Submit.Picked h b y v) :
    ∃ slots, Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Rows ram inputs h.nonce st j (Traffic.schedule h (b::bs)) t.entries xs slots ∧
      Reclaim.Object last.m.mem ∧ Ports last := by
  obtain ⟨p,code,ports⟩ := occurrences r boot actual stop pick
  obtain ⟨l,walk⟩ := layout r
  obtain ⟨slots,ord⟩ := timed l walk
  exact ⟨slots,ord,rows p ord,code,ports⟩

#print axioms rows
#print axioms scheduled

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
