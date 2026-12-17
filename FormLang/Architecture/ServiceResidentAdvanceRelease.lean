import FormLang.Architecture.ServiceResidentAdvanceVisit
namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z}

theorem Cycle.matches (h : Cycle r u w k b) :
    (∃ s y, b = .scan s (finish gs y)) ↔
      ServiceResident.Raw.Follows w (Echo.cursor a) (Traffic.receive (e.ack nonce)) ∧
      ∃ i l, Traffic.Walk u a.first (Traffic.send (e.bytes nonce)) i true (Traffic.send (e.bytes nonce)) ∧
        Traffic.Walk u i (Traffic.receive (e.ack nonce)) l true (Traffic.receive (e.ack nonce)) := by
  rw [← r.receipt.sent.origin.record]
  cases h with
  | accepted p _ _ =>
    rw [← p.matches r.anchor r.receipt.sent.origin]
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩
  | refused p =>
    rw [← p.matches r.anchor r.receipt.sent.origin]
    constructor
    · rintro ⟨_, _, h⟩; contradiction
    · rintro ⟨_, h⟩; contradiction

#print axioms Cycle.matches

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
