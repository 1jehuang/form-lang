import FormLang.Architecture.ServiceResidentResumeTotal
import FormLang.Architecture.ServiceResidentResumeObserve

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
variable {ph : Phase}

/-- Up to and including the decision boundary, use the actual previous
clock's cut, not a separate reconstruction of the call or scheduler. -/
def OldCut (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (ie : Bool)
    (u w : Status) (irq : Mask.Supply) (k : Nat) (ph : Phase) :=
  ∃ q, ph = latch q ∧ Repeat.drive origin ie u w irq k (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some q ∧
    ((∃ m endAt, Repeat.Cycle (h := h) r u w irq m endAt ∧ k ≤ m ∧
      Repeat.Tracked (h := h) r ie u w irq k (m-k) q ∧
      drive origin ie u w irq (m-k) ph = some (latch endAt)) ∨
     (¬Final ph ∧ ∀ left, ∃ view, Repeat.Cut (h := h) r ie u w irq k left q view none))

theorem before {priorEnd} (cy : Repeat.Cycle (h := h) r u w irq m priorEnd)
    (run : drive origin ie u w irq k (latch (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)))) = some ph) (le : k ≤ m) : OldCut (h := h) r ie u w irq k ph := by
  obtain ⟨full,stop⟩ := cy.execute ie
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists.mp ((Repeat.exact_time full stop k).1.mpr le)
  have path := hq.symm
  cases Option.some.inj (run.symm.trans (prior path))
  obtain ⟨_,_,tracked,again⟩ := cy.cut path
  exact ⟨q,rfl,path,.inl ⟨m,priorEnd,cy,le,tracked,prior again⟩⟩

def Later (ram : BootByteWalk.Bytes) (dev : Preemption.Device) (nonce : Nat)
    (x : XSt) (e : Entry) (rep : Report) (io : Repeat.Channels) (j : Nat) (ph : Phase) :=
  ((¬∃ q, Issue.choice x e = .run q) ∧ j ≤ writing e ∧ OnAnswer ram nonce e rep io j ph) ∨
    ∃ q out result steps, Jump ram dev x e rep q out result steps ∧
      j ≤ ServiceResidentStage.cost q.code.length ∧ OnStage e rep q io j ph

theorem Delivery.first (dly : Delivery (h := h) r u w irq m v o rep billIO last)
    (run : drive origin ie u w irq k (latch (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)))) = some ph) :
    OldCut (h := h) r ie u w irq k ph ∨
    ∃ j, k = m+o.span+j ∧ Later ram (f e.number) h.nonce o.sel o.entry rep (Repeat.channels v) j ph := by
  by_cases le : k ≤ m+o.span
  · exact .inl (before (.next dly.handoff) run le)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
  refine .inr ⟨j,rfl,?_⟩
  rw [drive_add] at run
  cases dly.fly ie with
  | bypass no _ _ cut _ =>
    rw [cut] at run
    exact .inl ⟨no,dly.served.work.writer (io := Repeat.channels v) run⟩
  | invoke event cut _ _ _ =>
    rw [cut] at run
    exact .inr ⟨_,_,_,_,event,event.before (io := Repeat.channels v) run⟩

#print axioms before
#print axioms Delivery.first

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
