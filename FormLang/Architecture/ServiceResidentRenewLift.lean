import FormLang.Architecture.ServiceResidentRenewEdges
import FormLang.Architecture.ServiceResidentRenewView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {ie : Bool} {i left : Nat} {ph : Notify.Phase} {view : Refusal.View} {q : S}

theorem lifted (p : Notify.Cut r ie u w i left ph view) :
    Cut r ie u w irq i left (latch ph) view := by
  refine ⟨?_, p.status.1, ⟨p.rx.1, Nat.le_trans p.rx.2 (Nat.add_le_add_left (by decide) _)⟩,
    ?_, p.clean, p.held, p.exterior, ?_, fun u' w' g hu hw _ =>
      drive_prior (p.replay u' w' g hu hw)⟩
  · rw [← p.seen]
    cases ph with
    | shared => rfl
    | send s => simp only [latch]; split <;> rfl
  · obtain ⟨m, hm, hs⟩ := p.sent
    have bound : m ≤ (e.bytes nonce ++ Notify.payload e.number).length := by
      rw [List.length_append, Notify.length, ← r.visit.receipt.sent.origin.record, Transmit.length v]
      exact hm
    exact ⟨m, Nat.le_trans hm (by decide), by rw [List.take_append_of_le_length bound, hs]⟩
  · have h := p.wipe
    cases ph with
    | send s => simp only [latch]; split <;> trivial
    | shared a =>
      cases a with
      | scan => trivial
      | wire state =>
        cases state <;> try trivial
        rename_i post
        cases post <;> try trivial
        exact ⟨false, h⟩

#print axioms lifted
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
