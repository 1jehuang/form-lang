import FormLang.Architecture.ServiceResidentIssueAgain
import FormLang.Architecture.ServiceResidentIssueBilled

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)

/-- Admission through sanitized publication for one ordered resident hit. -/
def Occurrence (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (x : XSt) (e : Entry) : Prop :=
  ∃ n s t fs y w b j z, Gate.Accepted z x e.frame.owner ∧
    Settled ram f nonce n s t fs x e y w b j ∧
    drive (elapsed x e) (Gate.entry z) = some ⟨target (choice x e), w⟩ ∧
    Controller.Sanitized ram e fs (Controller.publish b e.frame.owner) ∧
    j = ServiceResident.billed e

theorem Sweep.occurrences {ram f nonce last x cs es z xs ops a k origin}
    (s : Sweep ram f nonce last x cs es z xs ops a k) (c : Kept origin x) :
    Packet.Each (Occurrence ram f nonce) es xs := by
  induction s with
  | idle => exact .nil
  | hit _ pick _ admission _ d _ ih =>
    obtain ⟨_, _, _, _, accepted⟩ := admission
    exact .cons ⟨_, _, _, _, _, _, _, _, _, accepted, d, d.issue.run accepted,
      d.sanitized (c.stage.transport pick.frame), d.billed⟩ (ih (c.after pick d))

#print axioms Sweep.occurrences

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
