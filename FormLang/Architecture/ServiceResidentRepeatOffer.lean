import FormLang.Architecture.ServiceResidentRepeatHandoff
import FormLang.Architecture.ServiceResidentRepeatMeter
import FormLang.Architecture.ServiceResidentRepeatWords
import FormLang.Architecture.ServiceResidentRepeatNonzero

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Visit} {ph : Phase} {ie : Bool}

/-- Exact offer criterion for a new visit in the fixed resident projection. -/
theorem offered (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Within x e) :
    (∃ v o, Handoff (h := h) r u w irq m v o) ↔
      Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
      ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
        Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
        m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j := by
  rw [← Refill.offered (h := h) r lit permit false]
  constructor
  · rintro ⟨v, o, visit⟩
    exact ⟨v, visit.call.execute false⟩
  · rintro ⟨v, run, pc⟩
    obtain ⟨k, s, b, j, y, time, p, read⟩ := (Refill.probe (h := h) r lit permit false pc).mp run
    obtain ⟨o, next⟩ := leg read (kept p read) (meter p small) (fit r) f
    exact ⟨v, o, k, s, b, j, y, time, p, next⟩

#print axioms offered
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
