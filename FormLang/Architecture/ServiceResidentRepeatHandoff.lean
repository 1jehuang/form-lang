import FormLang.Architecture.ServiceResidentRepeatLeg
import FormLang.Architecture.ServiceResidentRepeatExact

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

def Handoff (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status)
    (irq : Mask.Supply) (m : Nat) (v : S) (o : Visit) : Prop :=
  ∃ k s b j y, m = k + Submit.price b s.reads j ∧ Permit.Accepted r h.enabled u w irq k s ∧
    Leg ram origin h e.frame.owner e.number bank s u w b j y v f o

/-- Terminal executions from reply publication. An earlier stop (including
STOP and bad refill) is never interpreted as a second service request. -/
inductive Cycle (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status)
    (irq : Mask.Supply) : Nat → Phase → Prop where
  | previous {m : Nat} {p : Refill.Phase} : Refill.Cycle (h := h) r u w irq m p → latch p = .prior p →
      Cycle r u w irq m (.prior p)
  | next {m : Nat} {v : S} {o : Visit} : Handoff (h := h) r u w irq m v o → Cycle r u w irq (m+o.span) o.finish

def Behavior (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status) (irq : Mask.Supply) :=
  (∃ m ph, Cycle (h := h) r u w irq m ph) ∨
  ∃ k s, Notify.Cycle r u w k (.send s) ∧ Renew.Reader ram origin h.nonce e a bank s ∧
    (Mask.Forever u w irq s ∨ ∃ i q, Mask.Stuck u w irq s i q)

theorem Handoff.call (p : Handoff (h := h) r u w irq m v o) :
    Refill.Cycle (h := h) r u w irq m (.read (.active v)) := by
  obtain ⟨_,_,_,_,_,rfl,ok,leg⟩ := p
  exact .refill ok (.probe leg.loaded)

theorem Handoff.entered (p : Handoff (h := h) r u w irq m v o) (ie : Bool) :
    drive origin ie u w irq m (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some (enter v) := by
  obtain ⟨run,endAt⟩ := p.call.execute ie
  have path := prior run
  rw [show latch (.read (.active v)) = enter v from ite_eq_left (show v.pc = 0x11ec40 from endAt)] at path
  exact path

theorem Cycle.execute (p : Cycle (h := h) r u w irq m ph) (ie : Bool) :
    drive origin ie u w irq m (latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph ∧ Final ph := by
  cases p with
  | previous prev same =>
    obtain ⟨run,stop⟩ := prev.execute ie
    have front := prior run
    rw [same] at front
    exact ⟨front,stop,same⟩
  | next ho =>
    have front := ho.entered ie
    obtain ⟨_,_,_,_,_,_,_,leg⟩ := ho
    obtain ⟨run,stop⟩ := leg.execute ie u w irq
    exact ⟨link front run,stop⟩

#print axioms Handoff
#print axioms Behavior
#print axioms Handoff.call
#print axioms Handoff.entered
#print axioms Cycle.execute

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
