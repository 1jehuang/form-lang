import FormLang.Architecture.ServiceResidentResumeWork
import FormLang.Architecture.ServiceResidentResumeCost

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
/-- A resumable guest event. Both endpoints belong to this request and
this device. The middle charge is the admitted reference run, not an
extra sequence of steps taken by the controller interpreter. -/
structure Jump (ram : BootByteWalk.Bytes) (dev : Preemption.Device) (x : XSt) (e : Entry)
    (a : Report) (q : Request) (out result : XSt) (steps : Nat) : Prop where
  paid : Issue.choice x e = .run q
  call : Transfer.Entered ram dev e q a.charged a.target.cpu a.result a.service
  entry : a.target.pc = 0x10040f
  ran : ∃ u z, Preemption.Invocation ram q a.target.cpu dev u z out steps
  complete : ServiceResidentReset.Complete q a.charged a.target.cpu out result
  reset : Reclaim.Reset (ServiceResidentReset.prime out) result
  response : e.response = Guest.Low.Wrapper.response result
  restored : a.result = ServicePilotRestoreRaw.raw result a.target.cpu.m.mem
  price : a.service = ServiceResidentStage.cost q.code.length + (steps+3) + 4126
  bound : steps+3 ≤ 24398

theorem Work.jump {ram f nonce count x e a} (h : Work ram f nonce count x e a) {q} (paid : Issue.choice x e = .run q) :
    ∃ out result steps, Jump ram (f count) x e a q out result steps := by
  obtain ⟨pc,call⟩ := h.transfer.invoke q paid
  obtain ⟨u,z,out,steps,result,inv,done,reset,response,restore,time,bound⟩ := cost (h.guest q paid)
  exact ⟨out,result,steps,paid,call,pc,⟨u,z,inv⟩,done,reset,response,restore,time,bound⟩

def writing (e : Entry) := Answer.delay e.response + 681
def stop (io : Repeat.Channels) (a : Report) := Phase.answer io ⟨0x11e848,a.pub⟩
def bill (e : Entry) := ServiceResident.billed e + writing e

/-- A contiguous first segment ends at publication for bypass or at guest
entry for invocation. Only a certified return starts a second segment. -/
inductive Flight (ram : BootByteWalk.Bytes) (origin : XSt) (ie : Bool) (u w : Status)
    (irq : Mask.Supply) (dev : Preemption.Device) (x : XSt) (e : Entry) (a : Report)
    (io : Repeat.Channels) (p : Phase) (m : Nat) : Prop where
  | bypass (no : ¬∃ q, Issue.choice x e = .run q)
      (zero : a.service = 0) (delay : Answer.delay e.response = 0)
      (beginAt : drive origin ie u w irq m p = some (.answer io (Answer.entry e.response a.result)))
      (endAt : drive origin ie u w irq (m+681) p = some (stop io a))
  | invoke {q out result steps}
      (event : Jump ram dev x e a q out result steps)
      (beginAt : drive origin ie u w irq m p = some (.stage io (Transfer.entry a.charged)))
      (endAt : drive origin ie u w irq (m+ServiceResidentStage.cost q.code.length) p =
        some (.stage io a.target))
      (resume : drive origin ie u w irq 4126 (returned io a.target.cpu out) =
        some (.answer io (Answer.entry e.response a.result)))
      (endAfter : drive origin ie u w irq (4126+writing e) (returned io a.target.cpu out) = some (stop io a))

#print axioms Work.jump

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
