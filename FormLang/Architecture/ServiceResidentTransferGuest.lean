import FormLang.Architecture.ServiceResidentTransferSource
import FormLang.Architecture.ServiceResidentTransferCopy
import FormLang.Architecture.ServiceResidentTransferReplay
import FormLang.Architecture.ServiceResidentTransferCharge
import FormLang.Architecture.ServiceResidentTransferPrior

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
open Sys.KResident (Entry)

/-- Observe the actual callee and return, rather than an independently
chosen ABI input with the same payload. Service includes staging once. -/
structure Entered (ram : BootByteWalk.Bytes) (dev : Preemption.Device) (e : Entry)
    (q : Request) (w c b : XSt) (j : Nat) : Prop where
  text : Code w.m.mem
  paid : Paid e.frame.owner q w
  path : Path e.frame.owner q 0x11e6cb w 0x10040f c (ServiceResidentStage.cost q.code.length)
  call : Handoff q w c
  guest : ∃ u z out steps result,
    Preemption.Invocation ram q c dev u z out steps ∧
    ServiceResidentReset.Complete q w c out result ∧
    e.response = Guest.Low.Wrapper.response result ∧ b = ServicePilotRestoreRaw.raw result c.m.mem ∧
    j = ServiceResidentStage.cost q.code.length + (steps+3) + 4126
  clean : ServicePilotRecurring.Cleared b ∧
    (∀ a, 0x11b900 ≤ a → a < 0x11c100 → Scrub.Low.byte b a = 0) ∧ b.r 8 = 0

private theorem invoked {ram w dev q r b j} (h : Issue.Service ram w dev (.run q) r b j) :
    ∃ c u z out steps result, Handoff q w c ∧ Preemption.Invocation ram q c dev u z out steps ∧
      ServiceResidentReset.Complete q w c out result ∧
      r = Guest.Low.Wrapper.response result ∧ b = ServicePilotRestoreRaw.raw result c.m.mem ∧
      j = ServiceResidentStage.cost q.code.length + (steps+3) + 4126 := by
  cases h with
  | invoke hand inv reset => exact ⟨_,_,_,_,_,_,hand,inv,reset,rfl,rfl,rfl⟩

variable {ram f nonce n s t fs x e y w b j z}

theorem paid_entry (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (g : Gate.Accepted z x e.frame.owner) {q} (h : Issue.choice x e = .run q) :
    ∃ c, drive (elapsed x e) (Gate.entry z) = some ⟨0x10040f,c⟩ ∧
      Entered ram (f n) e q w c b j := by
  have serve := d.service
  rw [h] at serve
  obtain ⟨c,u,r,out,steps,result,hand,inv,reset,response,returned,bill⟩ := invoked serve
  obtain ⟨text,sp,payment⟩ := source d h
  have path := certify payment sp hand
  refine ⟨c,?_,text,payment,path,hand,⟨_,_,_,_,_,inv,reset,response,returned,bill⟩,
    d.service.erasure d.issue.flag q h⟩
  rw [elapsed,drive_add,prior d.issue g _ (Nat.le_refl _),d.issue.run g,h]
  exact (path.replay text).2

theorem early (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (g : Gate.Accepted z x e.frame.owner) (h : ¬∃ q, Issue.choice x e = .run q) :
    drive (elapsed x e) (Gate.entry z) = some ⟨0x11e80a,w⟩ ∧ b = w ∧ j = 0 := by
  have service := d.service
  have reached := (prior d.issue g _ (Nat.le_refl _)).trans (d.issue.run g)
  unfold elapsed
  cases eq : Issue.choice x e with
  | run q => exact (h ⟨q,eq⟩).elim
  | reject | cancel =>
    rw [eq] at reached service
    refine ⟨reached,?_⟩
    generalize e.response = response at service
    cases service
    exact ⟨rfl,rfl⟩

#print axioms paid_entry
#print axioms early

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
