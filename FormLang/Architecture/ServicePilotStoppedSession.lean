import FormLang.Architecture.ServicePilotStopConverse
import FormLang.Architecture.ServicePilotWireCut
import FormLang.Architecture.ServicePilotMailStop
import FormLang.Architecture.ServicePilotPollStop
import FormLang.Architecture.ServicePilotFailureTail
import FormLang.Architecture.ServicePilotInvokeSafety

/-! Failure counterpart to ServicePilotSession. This is a buffered protocol
refusal, not a proof about any failed I/O. The greeting and every indicated
transfer must complete, including any paid reply. On missing input, one RX
operation must actually fail. The projection then assumes a failed serial
return and the same uninterrupted terminal path as FailureTail. A ready
slot here describes the logical cut *before* the volatile storage is erased.
The C implementation, hardware scheduling and physical delivery are external. -/
namespace FormLang.Architecture.ServicePilotStoppedSession
open Backend.X64 (XSt)
open Sys.KService (Request)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotMailExamples (serial)
open ServicePilotWireWindow (Block Bytes loop)
open ServicePilotWireStop (Refused Cut stop)
open ServicePilotWireCut (Stopped)
open ServicePilotMailStop (events)
open ServicePilotBootWindow (inputsOf)
open ServicePilotPollStop (Finished plan waits responsive)
open ServicePilotWirePoll (Status console)
open ServicePilotFailureTail (Tail report failureBytes)
open ServicePilotFinalScan (Post Output)

structure Halt (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (s : Status)
    (bs : Bytes) (c : Cut) (log : List Block) (unread : Bytes) (j : Nat)
    (w mid y : XSt) (k l : Nat) (o : Output) : Prop where
  refused : Refused 6 serial bs c
  wire : Stopped 6 serial bs c log unread
  account : ServicePilotMailStop.Result 6 serial c
  poll : Finished s c.reason log j
  machine : ServicePilotBootWindow.Prefix ram x f (events serial c) w mid y k l
  tail : Tail y s j o

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {bs unread : Bytes} {c : Cut} {log : List Block} {j k l : Nat} {o : Output}

theorem Halt.cut (h : Halt ram x f s bs c log unread j w mid y k l o) :
    stop 6 serial bs = some c :=
  ServicePilotStopConverse.recover h.refused (Nat.le_refl _) (Nat.le_refl _) (by decide)

theorem Halt.terminal (h : Halt ram x f s bs c log unread j w mid y k l o) :
    Post y 1 (counter mid) 0 (console s j) o := by
  rw [h.machine.guard]; exact h.tail.terminal

theorem Halt.bounded (h : Halt ram x f s bs c log unread j w mid y k l o) :
    j ≤ 1649000000 ∧ j + o.reads ≤ 1664000000 := by
  have account := h.wire.attempts
  have same : ServicePilotWireCut.timeoutReads c.reason = (waits c.reason).toNat := by
    cases c.reason <;> rfl
  rw [same] at account
  have := h.poll.bound
  have := h.tail.bounded
  omega

/-- The exact admitted calls include any final invocation whose reply is
left outstanding. The cut is in the same machine history, not a new load. -/
theorem Halt.at_call {as rest : List Request} {q : Request}
    (h : Halt ram x f s bs c log unread j w mid y k l o)
    (pick : inputsOf (events serial c) = as ++ q :: rest) :
    ServicePilotInvokeSafety.SafeAt ram x f w y (k+l) as q rest :=
  ServicePilotInvokeSafety.at_call h.machine pick

/-- Arbitrary stream: any delay or error pattern compatible with the
wire prefix and final poll is allowed. The diagnostic can still time out. -/
theorem finish (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule)
    (refusal : Refused 6 serial bs c) (wire : Stopped 6 serial bs c log unread)
    (poll : Finished s c.reason log j) :
    ∃ w mid y k l o, Halt ram x f s bs c log unread j w mid y k l o := by
  have account := ServicePilotMailStop.realizes refusal (Nat.le_refl _) (Nat.le_refl _) (by decide)
  obtain ⟨w,mid,y,k,l,m⟩ := ServicePilotBootWindow.prefix_run ram x f (events serial c)
  exact ⟨_,_,_,_,_,_,refusal,wire,account,poll,m,ServicePilotFailureTail.finish y s j⟩

/-- A refusal is realizable, including the missing-byte timeout, with
one status stream and a complete failure diagnostic. The witness is not
a claim that every port or caller will satisfy this contract. -/
theorem realize (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule)
    (parsed : stop 6 serial bs = some c) :
    ∃ s log unread j w mid y k l o, Halt ram x f s bs c log unread j w mid y k l o ∧
      o.status = 17 ∧ (report y s j).emitted = failureBytes := by
  have ref := (ServicePilotWireStop.sound parsed (Nat.le_refl _) (Nat.le_refl _) (by decide)).2
  obtain ⟨log,unread,wire⟩ := ServicePilotWireCut.exists_stopped ref (Nat.le_refl _)
    (Nat.le_refl _) (by decide)
  let n := (plan log).length
  let j := n + (waits c.reason).toNat * 1000000
  obtain ⟨w,mid,y,k,l,o,h⟩ := finish ram x f ref wire (ServicePilotPollStop.realize c.reason log)
  refine ⟨_,_,_,_,_,_,_,_,_,_,h,h.tail.status,?_⟩
  have ready := (ServicePilotFailureTail.always_ready y j).2.2
  have same : console (responsive n) j = console (fun _ => 0x21) j := by
    rw [ServicePilotPollStop.tx]; funext i
    change true = ((0x21 : UInt8) &&& 0x20 != 0)
    decide +kernel
  change (report y (responsive n) j).emitted = failureBytes
  rw [report,same]; exact ready

theorem refused_iff (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (bs : Bytes) :
    loop 6 serial bs = none ↔ ∃ s c log unread j w mid y k l o,
      Halt ram x f s bs c log unread j w mid y k l o ∧ o.status = 17 ∧
      (report y s j).emitted = failureBytes := by
  constructor
  · intro bad
    have h := (ServicePilotWireStop.cutoff_iff (w := serial) (n := 6) (Nat.le_refl _)
      (Nat.le_refl _) (by decide) bs).mpr bad
    obtain ⟨c,cut⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨s,log,unread,j,w,mid,y,k,l,o,h⟩ := realize ram x f cut
    exact ⟨s,c,log,unread,j,w,mid,y,k,l,o,h⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,h,_⟩
    exact (ServicePilotWireStop.sound h.cut (Nat.le_refl _) (Nat.le_refl _) (by decide)).1

/-- A fixed peer input, placement and stream determine both cuts, the
terminal observations and the full final byte projection. Scratch outside
these observations is not part of the claim. -/
theorem Halt.unique {d : Cut} {other : List Block} {suffix : Bytes} {i a b : Nat}
    {w' mid' y' : XSt} {p : Output} (h : Halt ram x f s bs c log unread j w mid y k l o)
    (r : Halt ram x f s bs d other suffix i w' mid' y' a b p) :
    c = d ∧ log = other ∧ unread = suffix ∧ j = i ∧ w = w' ∧ mid = mid' ∧ y = y' ∧ k = a ∧ l = b ∧
      (o.reads,o.status) = (p.reads,p.status) ∧ ServicePilotLiveDecode.bytes o.out =
        ServicePilotLiveDecode.bytes p.out ∧ ∀ q, q < 16 → o.out.r q = p.out.r q := by
  obtain rfl := Option.some.inj (h.cut.symm.trans r.cut)
  obtain ⟨rfl,rfl⟩ := h.wire.unique r.wire
  obtain rfl := h.poll.unique r.poll
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.machine.unique r.machine
  obtain ⟨obs,regs⟩ := h.terminal.agree r.terminal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,obs,
    h.terminal.wiped.trans r.terminal.wiped.symm,regs⟩

/-- Compare the machine projection, not the final mailbox slots. A
hypothetical matching last release cannot change a committed invocation. -/
theorem Halt.paid {w' mid' y' : XSt} {a b : Nat}
    (h : Halt ram x f s bs c log unread j w mid y k l o)
    (r : ServicePilotBootWindow.Prefix ram x f (ServicePilotBootWindow.offered c.paid)
      w' mid' y' a b) : w = w' ∧ mid = mid' ∧ y = y' ∧ k = a ∧ l = b :=
  h.machine.agree r h.account.calls

#print axioms Halt.unique
#print axioms Halt.paid
#print axioms Halt.cut
#print axioms Halt.terminal
#print axioms Halt.bounded
#print axioms Halt.at_call
#print axioms finish
#print axioms realize
#print axioms refused_iff

end FormLang.Architecture.ServicePilotStoppedSession
