import FormLang.Architecture.ServiceResidentCirculateOffer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}

/-- Early cleanup, successful outer intake (including denial or exhaustion
inside that batch), or an idle mask read. No device liveness premise. -/
def Behavior (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status) (irq : Mask.Supply) :=
  (∃ m ph, Resume.Early (h := h) r u w irq m (.prior ph)) ∨
  (∃ m s b j y v rows out, Issued (h := h) r u w irq m s b j y v rows out) ∨
  Resume.Idle (h := h) r u w irq

theorem classify (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (obj : Reclaim.Object x.m.mem)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Repeat.Within x e)
    (u w : Status) (irq : Mask.Supply) : Behavior (h := h) r u w irq := by
  rcases Refill.total (h := h) r lit permit u w irq with ⟨m,q,path⟩ | idle
  · cases path with
    | prior endAt => exact .inl ⟨_,_,.previous (.prior endAt) rfl,rfl⟩
    | refill accepted intake =>
      cases intake with
      | abort ready bad => exact .inl ⟨_,_,.previous (.refill accepted (.abort ready bad)) rfl,rfl⟩
      | probe read =>
        obtain ⟨rows,out,path⟩ := batch (credit accepted obj lit small) read f
        exact .inr (.inl ⟨_,_,_,_,_,_,rows,out,_,rfl,accepted,path⟩)
  · exact .inr (.inr idle)

#print axioms classify

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
