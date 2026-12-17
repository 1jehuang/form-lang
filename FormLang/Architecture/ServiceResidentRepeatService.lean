import FormLang.Architecture.ServiceResidentRepeatObserved
import FormLang.Architecture.ServiceResidentRepeatOffer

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

theorem Decision.service_iff {ram origin f nonce i count bank v sel e last xs u w n t} (h : Decision ram origin f nonce i count bank v sel e last xs u w n t) :
    (∃ io q, t = .issue io q) ↔ count < 2^64-1 := by
  cases h with
  | ready _ fit => exact ⟨fun _ => fit,fun _ => ⟨_,_,rfl⟩⟩
  | exhausted _ full => simp [full]

theorem Handoff.service_iff (p : Handoff (h := h) r u w irq m v o) :
    (∃ io q, o.finish = .issue io q) ↔ e.number < 2^64-1 := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := p
  exact a.decision.service_iff

/-- No postulated second CPU: the exact nonempty input condition plus a
representable next number characterizes reaching admission, including a
malformed packet, cancellation or insufficient balance. -/
theorem can_issue (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Within x e)
    (ie : Bool) (u w : Status) (irq : Mask.Supply) :
    (∃ i io q, drive origin ie u w irq i (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some (.issue io q) ∧ Issue.exit q.pc) ↔
    e.number < 2^64-1 ∧ ∃ m, Permit.requested a w ≠ 0 ∧ Permit.requested a w &&& h.enabled = Permit.requested a w ∧
      ∃ n s lo hi b j, Notify.Cycle r u w n (.send s) ∧ Permit.Sample u w irq s lo hi ∧
        Submit.ReadyRows h (Permit.requested a w) u w hi (Echo.cursor a+19) j b ∧
        m = n+Mask.acceptedCost (lo-s.reads) (hi-lo)+Submit.price b hi j := by
  constructor
  · rintro ⟨i,io,q,path,stop⟩
    have c := (observed r lit permit small ie (ph := .issue io q)).mpr ⟨path,stop⟩
    generalize eq : Phase.issue io q = t at c
    cases c with
    | previous => contradiction
    | @next k v o ho =>
      exact ⟨ho.service_iff.mp ⟨_,_,eq.symm⟩,k,(offered r lit permit small).mp ⟨_,_,ho⟩⟩
  · rintro ⟨fit,m,input⟩
    obtain ⟨v,o,ho⟩ := (offered r lit permit small).mpr input
    obtain ⟨io,q,eq⟩ := ho.service_iff.mpr fit
    obtain ⟨path,stop⟩ := (Cycle.next ho).execute ie
    rw [eq] at path stop
    exact ⟨_,_,_,path,stop⟩

#print axioms Decision.service_iff
#print axioms Handoff.service_iff
#print axioms can_issue

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
