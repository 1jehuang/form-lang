import FormLang.Architecture.ServiceResidentOuterEndpoint
import FormLang.Architecture.ServiceResidentOuterOnline
import FormLang.Architecture.ServiceResidentOuterClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

open ServiceResident
open ServiceResidentWipe.Scrub (Text)
open ServicePilotWirePoll (Status)
open Sys.KResident (readHeader)
open Charge (ledger)

/-- For arbitrary projected RX receipts, both a returned endpoint and each
selected alternative timer refusal start cleanup with the original exterior.
When no return is reached the live endpoint alone is framed. -/
def Receipt (mem : Bytes) (x : XSt) (f : Controller.Inputs) (st : Status)
    (j : Nat) (ops : List Traffic.Op) (tag : Raw.Tag) : Prop :=
  let rx := Traffic.stream false ops
  (tag = .rejected ∧ Raw.Head x st j ops ∧ ledger rx = [] ∧
    ∃ w, Abort.Rejected x w ∧ Post mem [] [] w 0x1003da false 20523) ∨
  ∃ h tail v w, readHeader rx = some (h,tail) ∧ Charge.At mem x f h (ledger rx) v ∧
    Charge.Endpoint mem x st j ops v w tag ∧ Charge.Readback h (ledger rx) w ∧
    Segment mem f h.nonce x (ledger rx) v ∧ Trace mem [] (bytes w) [] ∧
    Cleanup.FinishFor (Post mem [] []) mem w tag ∧
    ∀ e ∈ ledger rx, Cleanup.TimedFor (Post mem [] []) mem f h.nonce e

private theorem attach {mem w tag} (tr : Trace mem [] (bytes w) [])
    (endAt : Cleanup.Finish mem w tag) : Cleanup.FinishFor (Post mem [] []) mem w tag := by
  cases tag with
  | online | waiting => exact endAt
  | stopped | rejected => exact ⟨ServiceResidentBus.certify endAt,tr⟩

theorem receipt {mem cpu plan x f st d limit j ops tag} (boot : Startup.Run mem cpu plan x)
    (r : Raw.Receipt mem x f st d limit j ops tag) : Receipt mem x f st j ops tag := by
  have txt := Cleanup.initial boot
  have base := initial boot
  rcases Charge.statement r with ⟨bad,head,nil,_⟩ | ⟨h,tail,v,w,header,path,last,read⟩
  · obtain ⟨w,rejected,linked,off⟩ := early head txt
    exact .inl ⟨bad,head,nil,w,rejected,ServiceResidentBus.certify linked,base.move off⟩
  · have seg := origin path txt
    have tr := (base.move seg.frame.bytes).move (endpoint last)
    exact .inr ⟨h,tail,v,w,header,path,last,read,seg,tr,attach tr (Cleanup.finish last seg.text),
      fun e he => (seg.atCall e he).timed base⟩

#print axioms receipt

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
