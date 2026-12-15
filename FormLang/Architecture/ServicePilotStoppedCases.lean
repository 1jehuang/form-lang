import FormLang.Architecture.ServicePilotStopAccounts
import FormLang.Architecture.ServicePilotStoppedSession
import FormLang.Architecture.ServicePilotSession

/-! Buffered refusals on the stopped pilot path. The account is for the
actual mailbox events, including any outstanding reply before the wipe.
The machine counts admitted guest calls, not paid packets or UART reads.
These results assume `Halt`'s transfer and terminal contracts, not observed
port behavior or execution of the C driver. -/
namespace FormLang.Architecture.ServicePilotStoppedCases
open Backend.X64 (XSt)
open Sys.KService (Response)
open Sys.KServiceABI (Words)
open Sys.KServiceWindow (Packet)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotBootWindow (Prefix offered port)
open ServicePilotMailbox (calls)
open ServicePilotMailExamples (serial regular)
open ServicePilotWireWindow (Block Bytes peer)
open ServicePilotWireStop (Cut)
open ServicePilotMailStop (events final)
open ServicePilotWirePoll (Status)
open ServicePilotFinalScan (Output)
open ServicePilotStopExamples (Rejected inc incFrame stale)
open ServicePilotStopAccounts (Account)
open ServicePilotStoppedSession (Halt)

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {bs unread : Bytes} {c : Cut} {log : List Block} {j k l : Nat} {o : Output}

/-- The same bytes force the same cut. Transfer the paid account before
counting calls on the stopped session's own machine. -/
theorem of_rejected {d : Cut} {ps : List Packet} {m n : Nat} {u : Words}
    {rs : List (Nat × Response)} {out : List Response}
    (h : Halt ram x f s bs c log unread j w mid y k l o) (e : Rejected bs d ps m)
    (a : Account (offered d.paid) u rs out n) :
    c = d ∧ Account (events serial c) u rs out n ∧ counter y = 4 + n := by
  have eq := Option.some.inj (h.cut.symm.trans e.cut)
  subst d
  have actual : Account (events serial c) u rs out n := a.transfer h.account.log h.account.words
  exact ⟨rfl,actual,actual.count h.machine⟩

theorem partial_frame (h : Halt ram x f s [12,0,0] c log unread j w mid y k l o) :
    c = ⟨[],.short⟩ ∧ Account (events serial c) serial [] [] 0 ∧ counter y = 4 :=
  of_rejected h ServicePilotStopExamples.partial_frame ServicePilotStopAccounts.partial_frame

theorem oversized_header (h : Halt ram x f s [13,1] c log unread j w mid y k l o) :
    c = ⟨[],.oversized⟩ ∧ Account (events serial c) serial [] [] 0 ∧ counter y = 4 :=
  of_rejected h ServicePilotStopExamples.oversized_header ServicePilotStopAccounts.oversized_header

theorem missing_ack (h : Halt ram x f s incFrame c log unread j w mid y k l o) :
    c = ⟨[],.missing inc⟩ ∧ Account (events serial c) ⟨5,5,0,1,511,0,0,true⟩
      [(0,.result 42)] [.result 42] 1 ∧ counter y = 5 :=
  of_rejected h ServicePilotStopExamples.missing_ack ServicePilotStopAccounts.missing_ack

theorem stale_ack (h : Halt ram x f s stale c log unread j w mid y k l o) :
    c = ⟨[inc],.wrong inc 5⟩ ∧ Account (events serial c) ⟨4,4,0,1,511,0,0,true⟩
      [(0,.result 42),(0,.rejected)] [.result 42] 1 ∧ counter y = 5 :=
  of_rejected h ServicePilotStopExamples.stale_ack ServicePilotStopAccounts.stale_ack

theorem missing_last_ack
    (h : Halt ram x f s (peer 6 regular).dropLast c log unread j w mid y k l o) :
    c = ⟨regular.take 5,.missing (regular[5]'(by decide))⟩ ∧
      Account (events serial c) ⟨0,0,0,4,509,0,0,true⟩
        [(0,.result 42),(0,.rejected),(0,.rejected),(0,.invalid),(0,.result 255),(0,.cancelled)]
        [.result 42,.invalid,.result 255] 3 ∧ counter y = 7 :=
  of_rejected h ServicePilotStopExamples.missing_last_ack ServicePilotStopAccounts.missing_last_ack

private theorem paid_prefix (h : Halt ram x f s bs c log unread j w mid y k l o) :
    Prefix ram x f (offered c.paid) w mid y k l := by
  obtain ⟨_,_,_,_,_,p⟩ := ServicePilotBootWindow.prefix_run ram x f (offered c.paid)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.paid p
  exact p

/-- The replay spends another slot but does not run another guest. Compare
the raw states and both step counts, not poll streams or terminal outputs. -/
theorem ack_difference {t : Status} {d : Cut} {other : List Block} {suffix : Bytes}
    {i a b : Nat} {w' mid' y' : XSt} {p : Output}
    (h : Halt ram x f s incFrame c log unread j w mid y k l o)
    (r : Halt ram x f t stale d other suffix i w' mid' y' a b p) :
    calls port (events serial c) = calls port (events serial d) ∧
    counter y = 5 ∧ counter y' = 5 ∧
    (final serial c).words.slots = 5 ∧ (final serial d).words.slots = 4 ∧
    (final serial c).words.aSlots = 5 ∧ (final serial d).words.aSlots = 4 ∧
    w = w' ∧ mid = mid' ∧ y = y' ∧ k = a ∧ l = b := by
  obtain ⟨rfl,left,count⟩ := missing_ack h
  obtain ⟨rfl,right,count'⟩ := stale_ack r
  have paid := ServicePilotStopAccounts.ack_difference (paid_prefix h) (paid_prefix r)
  have same := h.account.calls.trans (paid.1.trans r.account.calls.symm)
  exact ⟨same,count,count',congrArg Words.slots left.words,congrArg Words.slots right.words,
    congrArg Words.aSlots left.words,congrArg Words.aSlots right.words,h.machine.agree r.machine same⟩

/-- Two modeled streams inhabit the comparison on one concrete placement.
The witness does not require the streams to agree. -/
theorem realize_acks :
    let ram : BootByteWalk.Bytes := fun _ => 0
    let x := ServicePilotSupContext.raw false
    let f := ServicePilotSession.exampleSchedule
    ∃ w mid y k l s c log unread j o t d other suffix i p,
      Halt ram x f s incFrame c log unread j w mid y k l o ∧
      Halt ram x f t stale d other suffix i w mid y k l p ∧
      counter y = 5 ∧ (final serial c).words.aSlots = 5 ∧ (final serial d).words.aSlots = 4 ∧
      o.status = 17 ∧ p.status = 17 := by
  intro ram x f
  obtain ⟨s,log,unread,j,w,mid,y,k,l,o,h,first,_⟩ :=
    ServicePilotStoppedSession.realize ram x f ServicePilotStopExamples.missing_ack.cut
  obtain ⟨t,other,suffix,i,_,_,_,_,_,p,r,second,_⟩ :=
    ServicePilotStoppedSession.realize ram x f ServicePilotStopExamples.stale_ack.cut
  obtain ⟨_,count,_,_,_,a,b,rfl,rfl,rfl,rfl,rfl⟩ := ack_difference h r
  exact ⟨_,_,_,_,_,s,_,log,unread,j,o,t,_,other,suffix,i,p,h,r,count,a,b,first,second⟩

#print axioms of_rejected
#print axioms partial_frame
#print axioms oversized_header
#print axioms missing_ack
#print axioms stale_ack
#print axioms missing_last_ack
#print axioms ack_difference
#print axioms realize_acks

end FormLang.Architecture.ServicePilotStoppedCases
