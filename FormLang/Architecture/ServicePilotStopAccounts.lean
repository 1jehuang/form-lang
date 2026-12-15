import FormLang.Architecture.ServicePilotBootWindow
import FormLang.Architecture.ServicePilotStopExamples

/-! The paid packets determine these serial accounts. The reference schedule
echoes every reply, including one still outstanding at a cut. We compare
retained words and commits, not the readiness of the final mailbox slot. -/
namespace FormLang.Architecture.ServicePilotStopAccounts
open Backend.X64 (XSt)
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceMailbox (Event act committed committedReceipts)
open BootByteWalk (Bytes)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotMailbox (calls replies selected)
open ServicePilotBootWindow (Prefix port)
open ServicePilotMailWindow (events)
open ServicePilotMailExamples (serial regular regular_receipts regular_replies regular_calls)
open ServicePilotWireStop (Cut)
open ServicePilotStopExamples (inc)

/-- Receipts include denials and cancellations. Only guest replies contribute
to the invocation count after the four embedded calls. -/
structure Account (es : List Event) (u : Words) (rs : List (Nat × Response))
    (out : List Response) (n : Nat) : Prop where
  words : (es.foldl act port).words = u
  receipts : committedReceipts port es = rs
  replies : replies port es = out
  calls : (calls port es).length = n

variable {es es' : List Event} {u : Words} {rs : List (Nat × Response)}
  {out : List Response} {n : Nat} {ram : Bytes} {x w mid y : XSt} {f : Schedule} {k l : Nat}

theorem Account.transfer (h : Account es u rs out n)
    (log : committed port es' = committed port es)
    (same : (es'.foldl act port).words = (es.foldl act port).words) :
    Account es' u rs out n := by
  refine ⟨same.trans h.words,?_,?_,?_⟩
  · rw [committedReceipts,log]; exact h.receipts
  · rw [ServicePilotMailbox.replies,selected,log]; exact h.replies
  · rw [ServicePilotMailbox.calls,selected,log]; exact h.calls

theorem Account.count_of_calls (h : Account es u rs out n)
    (same : ServicePilotMailbox.calls port es' = ServicePilotMailbox.calls port es)
    (p : Prefix ram x f es' w mid y k l) : counter y = 4 + n := by
  rw [p.count,same,h.calls]

theorem Account.count (h : Account es u rs out n)
    (p : Prefix ram x f es w mid y k l) : counter y = 4 + n :=
  h.count_of_calls rfl p

theorem partial_frame : Account (events serial (Cut.paid ⟨[],.short⟩)) serial [] [] 0 := by
  rw [ServicePilotStopExamples.partial_frame.paid]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem oversized_header : Account (events serial (Cut.paid ⟨[],.oversized⟩)) serial [] [] 0 := by
  rw [ServicePilotStopExamples.oversized_header.paid]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem missing_ack : Account (events serial (Cut.paid ⟨[],.missing inc⟩))
    ⟨5,5,0,1,511,0,0,true⟩ [(0,.result 42)] [.result 42] 1 := by
  rw [ServicePilotStopExamples.missing_ack.paid]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem stale_ack : Account (events serial (Cut.paid ⟨[inc],.wrong inc 5⟩))
    ⟨4,4,0,1,511,0,0,true⟩ [(0,.result 42),(0,.rejected)] [.result 42] 1 := by
  rw [ServicePilotStopExamples.stale_ack.paid]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The replay spends another slot but makes no additional guest call. -/
theorem ack_difference {w' mid' y' : XSt} {k' l' : Nat} :
    let a := events serial (Cut.paid ⟨[],.missing inc⟩)
    let b := events serial (Cut.paid ⟨[inc],.wrong inc 5⟩)
    Prefix ram x f a w mid y k l → Prefix ram x f b w' mid' y' k' l' →
    calls port a = calls port b ∧ counter y = 5 ∧ counter y' = 5 ∧
      (a.foldl act port).words.slots = 5 ∧ (b.foldl act port).words.slots = 4 := by
  intro a b p q
  exact ⟨rfl,missing_ack.count p,stale_ack.count q,
    congrArg Words.slots missing_ack.words,congrArg Words.slots stale_ack.words⟩

/-- The unacknowledged cancellation has already advanced the epoch. -/
theorem missing_last_ack :
    Account (events serial (Cut.paid ⟨regular.take 5,.missing (regular[5]'(by decide))⟩))
      ⟨0,0,0,4,509,0,0,true⟩
      [(0,.result 42),(0,.rejected),(0,.rejected),(0,.invalid),(0,.result 255),(0,.cancelled)]
      [.result 42,.invalid,.result 255] 3 := by
  rw [ServicePilotStopExamples.missing_last_ack.paid]
  exact ⟨by decide +kernel,regular_receipts,regular_replies,regular_calls⟩

#print axioms Account.transfer
#print axioms Account.count_of_calls
#print axioms Account.count
#print axioms partial_frame
#print axioms oversized_header
#print axioms missing_ack
#print axioms stale_ack
#print axioms ack_difference
#print axioms missing_last_ack

end FormLang.Architecture.ServicePilotStopAccounts
