import FormLang.Architecture.ServiceResidentResumeFlight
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
/-- No controller I/O while staging a call, reclaiming it, or preparing
a response. The same suffix is executable with arbitrary device tapes. -/
def Quiet (n : Nat) (s t : Phase) := ∀ origin ie u w irq, drive origin ie u w irq n s = some t

def OnStage (e : Entry) (a : Report) (q : Request) (io : Repeat.Channels) (k : Nat) (p : Phase) :=
  ∃ s, p = .stage io s ∧ Transfer.Cut e.frame.owner q a.charged a.target.cpu k s ∧
    Quiet (ServiceResidentStage.cost q.code.length-k) p (.stage io a.target)

/-- On the final scan tick the frame and erasure describe live RAM just
before restoring the caller's page-table view. 'finish' exposes both sides. -/
def OnReset (a : Report) (out result : XSt) (io : Repeat.Channels) (k : Nat) (p : Phase) :=
  let x := ServiceResidentReset.prime out
  ∃ s, p = finish io a.target.cpu.m.mem s ∧
    Reclaim.drive k ⟨0x11e713,x⟩ = some s ∧ Reclaim.Frame x s.cpu ∧
    (k < 4126 → Reclaim.Access x s) ∧ (Reclaim.stop s.pc ↔ k = 4126) ∧
    (∀ i, i < 256 → s.cpu.m.mem (ServiceResidentReset.address i) =
      if 20+11*i ≤ k then 0 else x.m.mem (ServiceResidentReset.address i)) ∧
    (2825 ≤ k → ServiceResidentReset.Clean s.cpu) ∧
    Reclaim.drive (4126-k) s = some ⟨0x11ea01,result⟩ ∧
    Quiet (4126-k) p (.answer io ⟨0x11ea01,a.result⟩)

def OnAnswer (ram : BootByteWalk.Bytes) (nonce : Nat) (e : Entry) (a : Report)
    (io : Repeat.Channels) (k : Nat) (p : Phase) :=
  ∃ s, p = .answer io s ∧ Answer.run k (Answer.entry e.response a.result) = some s ∧
    (k < writing e → Answer.Safe e.frame.owner s) ∧
    Controller.CleanStage s.cpu ∧ Preemption.Fresh ram s.cpu ∧
    Admission.Holds a.after s.cpu ∧ s.cpu.m.mem 0x11b408 = nonce ∧
    (∀ i, i < 16 → i ≠ e.frame.owner → ∀ d, d < 271 →
      Scrub.Low.byte s.cpu (ServiceResidentPacked.base i+d) =
        Scrub.Low.byte a.result (ServiceResidentPacked.base i+d)) ∧
    (Answer.delay e.response + 678 ≤ k → Controller.Sanitized ram e a.pending s.cpu) ∧
    Quiet (writing e-k) p (stop io a)

#print axioms Quiet
#print axioms OnStage
#print axioms OnReset
#print axioms OnAnswer

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
