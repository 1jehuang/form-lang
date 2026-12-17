import FormLang.Architecture.ServiceResidentResumeWork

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
theorem settle {ram f nonce n s t fs x e z y w b j}
    (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (g : Gate.Accepted z x e.frame.owner) (obj : Reclaim.Object x.m.mem)
    (ch : Transmit.Ports x) (clean : Controller.CleanStage x) :
    ∃ dst pub, Work ram f nonce n x e ⟨s,t,fs,z,y,w,dst,b,j,pub⟩ := by
  obtain ⟨dst,tr⟩ := Transfer.receipt d g
  have guest := fun q eq => Reclaim.reclaimed (obj.issued d) (tr.invoke q eq).2
  obtain ⟨v,p⟩ := Answer.publish (Answer.ready d)
  have after := d.sanitized clean
  have safe := p.safe d after
  obtain ⟨recEq,ticket,num,sess⟩ := p.output d
  have src : Transmit.Source ram f nonce x e v t fs :=
    ⟨⟨n,s,z,y,w,b,j,dst,d,tr,guest,fun h => ⟨(Answer.skipped d tr h).1,(Answer.skipped d tr h).2.1⟩,
      p,safe,d.billed⟩,p.sanitized after,p.bank d.output.bank,Transmit.publish (Transmit.settled ch d) p,
      p.code,p.owner,p.owner.symm ▸ p.initial.small,recEq,ticket,num,sess⟩
  exact ⟨dst,v,d,tr,guest,p,safe,src⟩

#print axioms settle

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
