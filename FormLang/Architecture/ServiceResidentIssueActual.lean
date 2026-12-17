import FormLang.Architecture.ServiceResidentIssueReport
import FormLang.Architecture.ServiceResidentIssueLaunch
import FormLang.Architecture.ServiceResidentIssueEvidence
import FormLang.Architecture.ServiceResidentIssueFirstLive
import FormLang.Architecture.ServiceResidentIssueCutSafe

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
open Enroll (machine)
open Sys.KResident.Review (Book)
open ServicePilotWirePoll (Status)

/-- The first CPU of the ordered execution is selected by the CALL on the
terminal relay machine, with the scheduler's projected cache preparation. -/
def First (ram : Bytes) (f : Controller.Inputs) (h : Header) (b : Batch)
    (y v : Enroll.S) (xs : List XSt) : Prop :=
  ∃ e tail, ∃ c : Call, ∃ w q r n s t parsed issued out j more,
    (play h.start b).entries = e::tail ∧ xs = w::more ∧ c.owner = e.frame.owner ∧
    c.probes = e.frame.owner+1 ∧
    Sys.KReady.X64.Native (Submit.translated (machine y) (machine v)) r q c.cost (22+16*c.probes) ∧
    r.m.mem (r.r RSP) = 0x11e550 ∧ Gate.Accepted (exec1 .ret r) w e.frame.owner ∧
    Settled ram f h.nonce n s t (tail.map Entry.frame) w e parsed issued out j ∧
    73 ≤ 23 + 16*c.probes + elapsed w e ∧ 23 + 16*c.probes + elapsed w e ≤ 406

theorem first_live {ram f h b y v origin bs es u z rs xs a k}
    (pick : Submit.Picked h b y v)
    (d : Completion ram f h origin (machine y) b bs es u z rs xs a k) : First ram f h b y v xs := by
  obtain ⟨e,tail,_,_,eq,_,_,call,_⟩ := pick.first
  obtain ⟨c,w,q,r,n,s,t,parsed,issued,out,j,more,head,owner,dist,native,rest⟩ := d.head eq
  rw [← call] at native
  exact ⟨e,tail,c,w,q,r,n,s,t,parsed,issued,out,j,more,eq,head,owner,dist,native,rest⟩

/-- A successful relay and all later approvals share one ordered set of
post-clear CPUs. Earlier deliveries are not replayed to obtain final RAM. -/
structure Result (ram : Bytes) (origin : XSt) (f : Controller.Inputs) (h : Header)
    (b : Batch) (bs : List Batch) (t : Stream.Trace) (u : State) (n : Book) (st : Status)
    (j : Nat) (y v : Enroll.S) (z : XSt) (rs : List Round) (xs : List XSt) (a k : Nat) : Prop
    extends Report ram origin f h b bs t u n st j (machine y) z rs xs a k where
  first : First ram f h b y v xs
  hits : Packet.Each (Occurrence ram f h.nonce) t.entries xs
  exterior : Outer.Keeps (machine y) z
  chain : ServiceResident.Cleanup.Chain ram f h.nonce t.entries z

/-- Look up by position, not by owner. Repeating an owner never identifies
its two selection states. Apply Occurrence.cuts at the returned state. -/
theorem Result.atIndex {ram origin f h b bs t u n st j y v z rs xs a k}
    (r : Result ram origin f h b bs t u n st j y v z rs xs a k) {i : Nat} {e}
    (row : t.entries[i]? = some e) : ∃ x, xs[i]? = some x ∧ Occurrence ram f h.nonce x e :=
  r.hits.atIndex row

#print axioms first_live
#print axioms Result.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
