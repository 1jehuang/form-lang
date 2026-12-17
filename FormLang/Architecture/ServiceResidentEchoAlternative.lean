import FormLang.Architecture.ServiceResidentEchoRecover
import FormLang.Architecture.ServiceResidentEchoVisibility
import FormLang.Architecture.ServiceResidentEchoReplay
import FormLang.Architecture.ServiceResidentEchoRows
import FormLang.Architecture.ServiceResidentEchoFull
import FormLang.Architecture.ServiceResidentEchoClean
import FormLang.Architecture.ServiceResidentEchoOrigin
import FormLang.Architecture.ServiceResidentEchoCases

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows)

/-- Replace the status and data tapes *after* a reached reply. Acceptance
requires both the right bytes and a successful walk. No alternate receipt
can release the owner before the AND, or expose a dirty slot on refusal. -/
theorem alternate {ram f nonce st j ops x e a v bank fs t}
    (s : Transmit.Sent ram f nonce st j ops x e a v bank fs t) (u d : Status) :
    ∃ m l pass n z,
      Outcome (Transmit.machine t) u d a.afterTX (cursor a) t.sent m l pass n z ∧
      (pass = true ↔ Follows d (cursor a) (Traffic.receive (e.ack nonce)) ∧
        ∃ k, Traffic.Walk u a.afterTX (Traffic.receive (e.ack nonce)) k true
          (Traffic.receive (e.ack nonce))) ∧
      ∀ k b, run u d k (initial (Transmit.machine t) a.afterTX (cursor a) t.sent) = some b →
        Controller.Sanitized ram e fs (machine b) ∧ Admission.Holds bank (machine b) ∧
        b.sent = t.sent ∧ b.mask = if pass ∧ n ≤ k+1 then z.mask else x.r 13 := by
  obtain ⟨ready,bytes,mask,_,clean,holds⟩ := prepared s
  obtain ⟨m,l,pass,n,z,h,_⟩ := classify _ u d a.afterTX (cursor a) _ ready
  refine ⟨m,l,pass,n,z,h,?_,?_⟩
  · rw [h.accepts ready,bytes]
  intro k b p
  obtain ⟨slots,bank',out⟩ := ((h.first k).2.2 b p).1.clean clean holds
  refine ⟨slots,bank',out,?_⟩
  cases pass with
  | false => simpa only [Bool.false_eq_true, false_and, ↓reduceIte] using (h.unchanged p).trans mask
  | true =>
    rw [h.visible ready p,mask]
    simp only [true_and, ← Nat.not_lt (a := k+1), ite_not]

#print axioms alternate

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
