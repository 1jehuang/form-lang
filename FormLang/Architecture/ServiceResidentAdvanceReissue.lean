import FormLang.Architecture.ServiceResidentAdvancePlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem reissue {ram nonce} {e : Entry} {s t} {y : XSt} {d : Entry} {ds : List Entry}
    (l : Controller.Live ram nonce e.number s (d.frame :: ds.map Entry.frame) y)
    (guarded : ∃ u, Gate.Accepted u y d.frame.owner) (code : Code y.m.mem)
    (words : Issue.Words y) (serial : Serial e (d::ds))
    (ledger : Sys.KServiceSession.Step s d.frame d.response t)
    (balance : d.post = t d.frame.owner) (f : Controller.Inputs) :
    ∃ v w b j, Issue.Settled ram f nonce e.number s t (ds.map Entry.frame) y d v w b j := by
  obtain ⟨u, hit⟩ := guarded
  obtain ⟨number, fit⟩ := serial
  obtain ⟨_, _, delivered⟩ := Controller.deliver (e := d) (fs := ds.map Entry.frame) l
    hit.cleared.2.2.2.1 ledger number fit balance f
  have origin : Issue.At ram f nonce y d :=
    ⟨⟨code, ⟨u, hit⟩, ⟨_, _, _, _, _, _, delivered⟩⟩, words⟩
  obtain ⟨v, checked⟩ := origin.1.checked
  exact ⟨v, Issue.settle origin checked delivered⟩

#print axioms reissue

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
