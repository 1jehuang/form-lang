import FormLang.Architecture.ServiceResidentResumeDelivery
import FormLang.Architecture.ServiceResidentResumeExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}
variable {ph : Repeat.Phase}

structure Early (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status)
    (irq : Mask.Supply) (m : Nat) (ph : Repeat.Phase) : Prop where
  cycle : Repeat.Cycle (h := h) r u w irq m ph
  closed : latch ph = .prior ph

def Idle (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status) (irq : Mask.Supply) :=
  ∃ k s, Notify.Cycle r u w k (.send s) ∧ Renew.Reader ram origin h.nonce e a bank s ∧
    (Mask.Forever u w irq s ∨ ∃ i q, Mask.Stuck u w irq s i q)

def Behavior (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status) (irq : Mask.Supply) :=
  (∃ m ph, Early (h := h) r u w irq m ph) ∨
  (∃ m v o rep billIO last, Delivery (h := h) r u w irq m v o rep billIO last) ∨
  Idle (h := h) r u w irq

theorem Early.execute (p : Early (h := h) r u w irq m ph) (ie : Bool) :
    drive origin ie u w irq m (latch (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)))) = some (.prior ph) ∧ Final (.prior ph) := by
  obtain ⟨run,out⟩ := p.cycle.execute ie
  have endAt := prior run
  rw [p.closed] at endAt
  exact ⟨endAt,out,p.closed⟩

private theorem no_issue {p : Repeat.Phase} (off : ¬∃ io q, p = .issue io q) :
    latch p = .prior p := by
  cases p with
  | issue io q => exact (off ⟨io,q,rfl⟩).elim
  | _ => rfl

/-- Every tape either leads to a return and teardown, another attempt
(paid or skipped), or an unbounded or blocked low-mask wait. -/
theorem total (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (obj : Reclaim.Object x.m.mem)
    (lit : Renew.Literal x.m.mem) (permit : Permit.Has h.enabled x e) (small : Repeat.Within x e)
    (u w : Status) (irq : Mask.Supply) : Behavior (h := h) r u w irq := by
  rcases Repeat.total r lit permit small u w irq with ⟨m,ph,c⟩ | idle
  · cases c with
    | previous a eq => exact .inl ⟨_,_,.previous a eq,rfl⟩
    | next p =>
      by_cases fit : e.number < 2^64-1
      · exact .inr (.inl ⟨_,_,_,deliver p obj lit fit⟩)
      · exact .inl ⟨_,_,.next p,no_issue (fun h => fit (p.service_iff.mp h))⟩
  · exact .inr (.inr idle)

#print axioms Early.execute
#print axioms total

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
