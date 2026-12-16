import FormLang.Architecture.ServiceResidentIssueService

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident (Entry)
open ServiceResidentPacked (clear)
open ServiceResidentStage (Ready)

/-- A real post-admission execution, not equality with a reconstructed CPU.
The delivery supplies the approved ledger and the device index. Its return
state and service price are not used as outputs of the new execution. -/
structure Settled (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce n : Nat) (s t : Bank)
    (fs : List Sys.KServiceSession.Frame) (x : XSt) (e : Entry) (y w b : XSt) (j : Nat) : Prop where
  origin : Packet.Origin ram f nonce x e
  projected : ∃ v k, Controller.Delivery ram f nonce n s t fs x e v k
  issue : Execution x e y w
  entered : Admission.Holds t w ∧ Ready w ∧ Preemption.Fresh ram w ∧
    (∀ q, choice x e = .run q → ServiceResidentStage.Paid e.frame.owner q w)
  service : Service ram w (f n) (choice x e) e.response b j
  post : Admission.Post s t e.frame x b e.response j
  fresh : Preemption.Fresh ram b
  caller : b.r RSP = x.r RSP ∧ b.r 13 = x.r 13 ∧ b.r 5 = x.r 5 ∧ b.r 14 = x.r 14
  clearSlot : ServiceResidentPacked.Cleared b (clear b e.frame.owner) e.frame.owner
  output : Publish.Post e t (clear b e.frame.owner) nonce

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
