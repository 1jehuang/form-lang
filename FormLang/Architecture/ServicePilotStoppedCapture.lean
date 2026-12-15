import FormLang.Architecture.ServicePilotStoppedSession
import FormLang.Architecture.ServicePilotCutBytes

/-! A refused-input oracle complementary to ServicePilotCapture. Compute
the greeting, all paid replies, the complete failure message and the unread
suffix from peer bytes alone. The failure message contains no call count:
the internal count is a prediction, not an observation by the peer.
The theorem characterizes realizability with a completed diagnostic. The
port can also stall during that diagnostic; a halted session need not print
this entire transcript. No claim of physical UART or C equivalence. -/
namespace FormLang.Architecture.ServicePilotStoppedCapture
open Backend.X64 (XSt)
open Sys.KServiceMailbox (committedReceipts)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotBootWindow (port)
open ServicePilotMailExamples (serial)
open ServicePilotMailStop (events)
open ServicePilotWireWindow (Bytes Block)
open ServicePilotWireStop (Cut stop)
open ServicePilotWireCut (leftover replies)
open ServicePilotWirePoll (Status)
open ServicePilotPollStop (plan)
open ServicePilotCapture (txBytes)
open ServicePilotFailureTail (report failureBytes)
open ServicePilotStoppedSession (Halt)
open ServicePilotFinalScan (Output)

def predict (bs : Bytes) : Option (Bytes × Bytes × Nat) := do
  let c ← stop 6 serial bs
  let es := events serial c
  let payload := replies 6 (committedReceipts port es)
  return ([77,65,73,76,10] ++ payload.flatten ++ failureBytes, leftover 6 bs c,
    4 + (ServicePilotMailbox.calls port es).length)

def output (s : Status) (log : List Block) (j : Nat) (y : XSt) :=
  txBytes (plan log) ++ (report y s j).emitted

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {bs unread : Bytes} {c : Cut} {log : List Block} {j k l : Nat} {o : Output}

theorem exact (h : Halt ram x f s bs c log unread j w mid y k l o)
    (full : (report y s j).emitted = failureBytes) :
    predict bs = some (output s log j y,unread,counter y) := by
  have suffix : leftover 6 bs c = unread := h.wire.leftover_eq
  rw [predict,h.cut,output,ServicePilotCutBytes.tx h.wire h.account,full,h.machine.count]
  simp only [Option.bind_eq_bind,Option.bind,suffix]; rfl

theorem iff_halt (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (bs out tail : Bytes) (n : Nat) :
    predict bs = some (out,tail,n) ↔ ∃ s c log j w mid y k l o,
      Halt ram x f s bs c log tail j w mid y k l o ∧ o.status = 17 ∧
      (report y s j).emitted = failureBytes ∧ out = output s log j y ∧ n = counter y := by
  constructor
  · intro ok
    cases parsed : stop 6 serial bs with
    | none => rw [predict,parsed] at ok; contradiction
    | some cut =>
      obtain ⟨s,log,unread,j,w,mid,y,k,l,o,h,bad,full⟩ := ServicePilotStoppedSession.realize ram x f parsed
      obtain ⟨sent,pair⟩ := Prod.mk.inj (Option.some.inj (ok.symm.trans (exact h full)))
      obtain ⟨rfl,count⟩ := Prod.mk.inj pair
      exact ⟨_,_,_,_,_,_,_,_,_,_,h,bad,full,sent,count⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,h,_,full,rfl,rfl⟩
    exact exact h full

/-- Complete and refused predictors are disjoint and exhaustive. This is
about the peer's buffered input, not a guarantee of diagnostic progress. -/
theorem partition (bs : Bytes) :
    (predict bs).isSome ↔ (ServicePilotCapture.predict bs).isSome = false := by
  have refusal := ServicePilotWireStop.cutoff_iff (n := 6) (w := serial)
    (Nat.le_refl _) (Nat.le_refl _) (by decide) bs
  rw [predict,ServicePilotCapture.predict]
  cases a : stop 6 serial bs <;> cases b : ServicePilotWireWindow.loop 6 serial bs <;>
    rw [a,b] at refusal <;> simp_all

def check (bs out tail : Bytes) := (predict bs).map (fun p => (p.1,p.2.1)) == some (out,tail)

theorem check_iff (bs out tail : Bytes) : check bs out tail ↔ ∃ n, predict bs = some (out,tail,n) := by
  rw [check,beq_iff_eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨seen,left,n⟩,eq,ok⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
    exact ⟨_,eq⟩
  · rintro ⟨n,ok⟩; exact ⟨_,ok,rfl⟩

#print axioms exact
#print axioms iff_halt
#print axioms partition
#print axioms check_iff

end FormLang.Architecture.ServicePilotStoppedCapture
