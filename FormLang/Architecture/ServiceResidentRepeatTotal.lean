import FormLang.Architecture.ServiceResidentRepeatHandoff
import FormLang.Architecture.ServiceResidentRepeatWords
import FormLang.Architecture.ServiceResidentRepeatMeter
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

/-- Exhaustion need not be ruled out by the host. After the idle mask is
accepted there is no new liveness condition, even when count is maximal. -/
theorem total (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Within x e)
    (u w : Status) (irq : Mask.Supply) : Behavior (h := h) r u w irq := by
  rcases Refill.total (h := h) r lit permit u w irq with ⟨m,q,path⟩ | idle
  · left
    cases path with
    | prior endAt => exact ⟨_,_,.previous (.prior endAt) rfl⟩
    | refill accepted outcome =>
      cases outcome with
      | abort ready bad => exact ⟨_,_,.previous (.refill accepted (.abort ready bad)) rfl⟩
      | probe read =>
        obtain ⟨o,played⟩ := leg read (kept accepted read) (meter accepted small) (fit r) f
        exact ⟨_,_,.next (o := o) ⟨_,_,_,_,_,rfl,accepted,played⟩⟩
  · exact .inr idle

theorem Cycle.unique {i q} (p : Cycle (h := h) r u w irq m ph)
    (p' : Cycle (h := h) r u w irq i q) : m = i ∧ ph = q := by
  obtain ⟨run,stop⟩ := p.execute false
  obtain ⟨run',stop'⟩ := p'.execute false
  have eq := (exact_time run' stop' m).2.1.mp ⟨_,run,stop⟩
  subst m
  exact ⟨rfl,Option.some.inj (run.symm.trans run')⟩

#print axioms total
#print axioms Cycle.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
