import FormLang.Architecture.ServiceResidentNotifyView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

theorem lifted (r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z)
    {ie i left ph s} (p : Advance.Cut r.visit ie u w i left ph s) :
    Cut r ie u w i left (arrive ph) s := by
  refine ⟨?_, ⟨p.status.1, Nat.le_trans p.status.2 (Nat.add_le_add_left (by decide) _)⟩,
    p.rx, ?_, p.clean, p.held, p.exterior, ?_, fun u' w' irq hu hw =>
      drive_prior (p.replay u' w' irq hu hw)⟩
  · rw [← p.seen]
    unfold arrive
    split
    · split
      · rw [snapshot, entry_cpu]; rfl
      · rfl
    · rfl
  · obtain ⟨m, hm, hs⟩ := p.sent
    have bound : m ≤ (e.bytes nonce).length := by
      rw [← r.visit.receipt.sent.origin.record, Transmit.length v]
      exact hm
    exact ⟨m, Nat.le_trans hm (by decide), by rw [List.take_append_of_le_length bound, hs]⟩
  · have h := p.wipe
    unfold arrive
    split
    · split
      · trivial
      · exact h
    · exact h

#print axioms lifted
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
