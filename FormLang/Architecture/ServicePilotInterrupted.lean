import FormLang.Architecture.ServicePilotCutInput
import FormLang.Architecture.ServicePilotCutTx
import FormLang.Architecture.ServicePilotCutHistoryLink
import FormLang.Architecture.ServicePilotPollTail
import FormLang.Architecture.ServicePilotStopConverse
import FormLang.Architecture.ServicePilotInvokeSafety

/-! Arbitrary line errors or stalls during a *parsable* six-frame pilot
exchange. The full peer conversation only supplies candidate bytes. Stop
at the first failed transfer and recover the ledger from the RX bytes
that actually moved, even if the greeting or a reply was never completed.
The atomic mailbox, projected supervisor, successful guest returns, intact
control, completing I/O and terminal wipe have the same assumptions as
Session and FailureTail. This does not run the C, prove physical delivery,
or turn a count of reads into elapsed time. -/
namespace FormLang.Architecture.ServicePilotInterrupted
open Backend.X64 (XSt)
open Sys.KService (Request)
open Sys.KServiceWindow (Packet)
open ServicePilotWireWindow (Bytes Dialog loop traffic)
open ServicePilotWirePoll (Status ByteOp pump ops hello console)
open ServicePilotSession (Session parsed plan exchange)
open ServicePilotWireStop (Cut stop)
open ServicePilotMailExamples (serial)
open ServicePilotMailStop (events)
open ServicePilotBootWindow (Prefix inputsOf offered port)
open ServicePilotHistory (Schedule History)
open ServicePilotRecurring (counter)
open ServicePilotMailbox (calls replies)
open ServicePilotFailureTail (Tail)
open ServicePilotFinalScan (Output)
open ServicePilotCutBytes (rxBytes)

/-- A missing echo in the RX projection does *not* imply that its reply
was sent. We do not use the completed-reply postcondition of a buffered Halt. -/
structure Interrupted (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (s : Status)
    (bs : Bytes) (ps : List Packet) (d : Dialog) (c : Cut) (w mid y : XSt) (k l : Nat)
    (o : Output) : Prop where
  wire : parsed ps bs d
  failure : (exchange s d).success = false
  cut : stop 6 serial (rxBytes (exchange s d).moved) = some c
  machine : Prefix ram x f (events serial c) w mid y k l
  tail : Tail y s (exchange s d).next o

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {bs : Bytes} {ps : List Packet} {d : Dialog} {c : Cut} {k l : Nat} {o : Output}
  {moved rest : List ByteOp} {bad : ByteOp}

private theorem locate (p : parsed ps bs d) (eq : plan d = moved ++ bad :: rest) :
    ∃ c, stop 6 serial (rxBytes moved) = some c ∧ c.paid <+: ps ∧
      ServicePilotCutRx.Location serial ps moved bad c := by
  obtain ⟨_,ex⟩ := ServicePilotBootWindow.exchange p.1
  rw [plan,p.2.2.2] at eq
  obtain ⟨cut,h,hp,_,loc⟩ := ServicePilotCutRx.recover ex.window
    (by rw [p.1]; exact Nat.le_refl _) (by rw [p.1]; exact Nat.le_refl _)
    (by decide) (by rw [p.1]; decide) eq
  rw [p.1] at h
  exact ⟨cut,ServicePilotStopConverse.recover h (Nat.le_refl _) (Nat.le_refl _) (by decide),hp,loc⟩

private theorem cut_account {xs : Bytes} (cut : stop 6 serial xs = some c) :
    ServicePilotMailStop.Result 6 serial c :=
  ServicePilotMailStop.realizes (ServicePilotWireStop.sound cut (Nat.le_refl _)
    (Nat.le_refl _) (by decide)).2 (Nat.le_refl _) (Nat.le_refl _) (by decide)

private theorem read_cap (p : parsed ps bs d) (s : Status) :
    (exchange s d).next ≤ 1649000000 := by
  obtain ⟨_,ex⟩ := ServicePilotBootWindow.exchange p.1
  have size : (plan d).length ≤ 1649 := by
    rw [plan,ServicePilotWirePoll.length,p.2.2.2]
    have bound := ex.bound
    rw [← ServicePilotWireWindow.volume_eq ex.window 6] at bound
    exact bound
  have cap : (exchange s d).next ≤ 0 + (plan d).length * 1000000 :=
    (ServicePilotWirePoll.account s 1000000 0 (plan d)).limit
  omega

/-- Recover the paid prefix and read cap from the wire alone, before any boot. -/
theorem interrupted_cut {ps : List Packet} {bs : Bytes} {d : Dialog} {s : Status}
    (p : parsed ps bs d) (failure : (exchange s d).success = false) :
    ∃ c, stop 6 serial (rxBytes (exchange s d).moved) = some c ∧
      ServicePilotMailStop.Result 6 serial c ∧ c.paid <+: ps ∧
      (exchange s d).next ≤ 1649000000 := by
  obtain ⟨bad,rest,_,eq,_⟩ := ServicePilotWirePoll.pump_failure failure
  obtain ⟨cut,h,hp,_⟩ := locate p eq
  exact ⟨cut,h,cut_account h,hp,read_cap p s⟩

theorem Interrupted.account (h : Interrupted ram x f s bs ps d c w mid y k l o) :
    ServicePilotMailStop.Result 6 serial c :=
  cut_account h.cut

/-- The prefix is replayable up to the same status index. Its next byte
fails, either on the first line error or after a full budget of misses
(`ServicePilotWirePoll.transfer_failure_iff`). No byte at that index moves. -/
theorem interrupted_first (p : parsed ps bs d) (failure : (exchange s d).success = false)
    (cut : stop 6 serial (rxBytes (exchange s d).moved) = some c) :
    let r := exchange s d
    ∃ bad rest j, plan d = r.moved ++ bad :: rest ∧
      pump s 1000000 0 r.moved = ⟨j,true,r.moved⟩ ∧
      ServicePilotSerial.transfer s bad.1 j 1000000 = (r.next,false) ∧
      c.paid <+: ps ∧ ServicePilotCutRx.Location serial ps r.moved bad c ∧
      ServicePilotCutTx.Balance serial c r.moved bad ∧ ServicePilotCutInput.Remainder bs d r.moved bad rest := by
  obtain ⟨bad,tail,j,eq,pre,fail⟩ := ServicePilotWirePoll.pump_failure failure
  obtain ⟨_,parsedCut,hp,loc⟩ := locate p eq
  obtain rfl := Option.some.inj (parsedCut.symm.trans cut)
  exact ⟨bad,tail,j,eq,pre,fail,hp,loc,
    ServicePilotCutTx.balance loc (cut_account cut) (Nat.le_refl _) (Nat.le_refl _) (by decide),
    ServicePilotCutInput.recover p eq⟩

theorem Interrupted.first (h : Interrupted ram x f s bs ps d c w mid y k l o) :
    let r := exchange s d
    ∃ bad rest j, plan d = r.moved ++ bad :: rest ∧
      pump s 1000000 0 r.moved = ⟨j,true,r.moved⟩ ∧
      ServicePilotSerial.transfer s bad.1 j 1000000 = (r.next,false) ∧
      c.paid <+: ps ∧ ServicePilotCutRx.Location serial ps r.moved bad c ∧
      ServicePilotCutTx.Balance serial c r.moved bad ∧ ServicePilotCutInput.Remainder bs d r.moved bad rest :=
  interrupted_first h.wire h.failure h.cut

theorem Interrupted.bounded (h : Interrupted ram x f s bs ps d c w mid y k l o) :
    (exchange s d).next ≤ 1649000000 ∧ (exchange s d).next + o.reads ≤ 1664000000 := by
  have cap := read_cap h.wire s
  have diag := h.tail.bounded
  omega

/-- A failed attempt consumes its own budget, not the budgets of any
unattempted suffix. This includes an error on the first greeting byte. -/
theorem Interrupted.attempts (h : Interrupted ram x f s bs ps d c w mid y k l o) :
    let r := exchange s d
    r.moved.length + 1 ≤ r.next ∧ r.next ≤ (r.moved.length + 1) * 1000000 := by
  obtain ⟨bad,_,j,_,pre,fail,_⟩ := h.first
  have a := ServicePilotWirePoll.account s 1000000 0 (exchange s d).moved
  rw [pre] at a
  have lo : (exchange s d).moved.length ≤ j := by simpa using a.start
  have hi : j ≤ (exchange s d).moved.length * 1000000 := by simpa using a.limit
  have endBound := ServicePilotSerial.budget s bad.1 j 1000000
  rw [fail] at endBound
  change (exchange s d).next ≤ j + 1000000 at endBound
  have progress : j < (exchange s d).next := by
    rcases (ServicePilotWirePoll.transfer_failure_iff ..).mp fail with ⟨eq,_⟩ | ⟨k,_,eq,_⟩ <;> omega
  dsimp only
  omega

/-- Unreceived input, how much of a reply was transmitted, and the reason
for stopping do not determine additional paid calls. Holding only the RX
prefix fixed suffices, even for different candidate peer conversations. -/
theorem Interrupted.agree {s' : Status} {bs' : Bytes} {ps' : List Packet} {d' : Dialog}
    {c' : Cut} {w' mid' y' : XSt} {k' l' : Nat} {o' : Output}
    (a : Interrupted ram x f s bs ps d c w mid y k l o)
    (b : Interrupted ram x f s' bs' ps' d' c' w' mid' y' k' l' o')
    (same : rxBytes (exchange s d).moved = rxBytes (exchange s' d').moved) :
    c = c' ∧ w = w' ∧ mid = mid' ∧ y = y' ∧ k = k' ∧ l = l' := by
  have cut := a.cut
  rw [same] at cut
  obtain rfl := Option.some.inj (cut.symm.trans b.cut)
  exact ⟨rfl,a.machine.unique b.machine⟩

/-- A hypothetical completed run reaches this precise machine with the
same guest step counts. The interrupted controller itself never resumes. -/
theorem Interrupted.continuation {s' : Status} {bs' : Bytes} {d' : Dialog}
    {w' mid' y' : XSt} {k' l' : Nat} {o' : Output}
    (h : Interrupted ram x f s bs ps d c w mid y k l o)
    (r : Session ram x f s' bs' ps d' w' mid' y' k' l' o') :
    w = w' ∧ mid = mid' ∧ k = k' ∧
    ∃ es b, offered ps = events serial c ++ es ∧ l' = l + b ∧
      let device := ServicePilotMailStop.final serial c
      History ram f (counter y) y (calls device es) (replies device es) y' b := by
  obtain ⟨_,_,_,_,_,_,hp,_⟩ := h.first
  obtain ⟨start,boot,cost,_,_,rest⟩ := ServicePilotCutHistoryLink.link h.machine r.machine hp
  exact ⟨start,boot,cost,rest⟩

theorem Interrupted.at_call {as rest : List Request} {q : Request}
    (h : Interrupted ram x f s bs ps d c w mid y k l o)
    (pick : inputsOf (events serial c) = as ++ q :: rest) :
    ServicePilotInvokeSafety.SafeAt ram x f w y (k+l) as q rest :=
  ServicePilotInvokeSafety.at_call h.machine pick

theorem finish (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (p : parsed ps bs d)
    (failure : (exchange s d).success = false) :
    ∃ c w mid y k l o, Interrupted ram x f s bs ps d c w mid y k l o := by
  obtain ⟨cut,h,_⟩ := interrupted_cut p failure
  obtain ⟨w,mid,y,k,l,machine⟩ := ServicePilotBootWindow.prefix_run ram x f (events serial cut)
  exact ⟨cut,w,mid,y,k,l,_,p,failure,h,
    machine,ServicePilotFailureTail.finish y s _⟩

/-- No fairness or per-byte success hypothesis. A successful transfer can
still time out during diagnostics. A failed transfer always takes status 17. -/
theorem classify (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (s : Status)
    (ok : loop 6 serial bs = some d) :
    (∃ ps w mid y k l o, Session ram x f s bs ps d w mid y k l o) ∨
    ∃ ps c w mid y k l o, Interrupted ram x f s bs ps d c w mid y k l o ∧ o.status = 17 := by
  cases h : (exchange s d).success with
  | true => exact .inl (ServicePilotSession.accepted ram x f ok h)
  | false =>
    obtain ⟨ps,rs,six,win,src,log⟩ := ServicePilotWireWindow.sound ok (Nat.le_refl _)
      (Nat.le_refl _) (by decide)
    obtain ⟨_,ex⟩ := ServicePilotBootWindow.exchange six
    obtain ⟨rfl,_⟩ := ex.window.unique win
    obtain ⟨c,w,mid,y,k,l,o,r⟩ := finish ram x f (ps := ps) ⟨six,ok,src,log⟩ h
    exact .inr ⟨_,_,_,_,_,_,_,_,r,r.tail.status⟩

#print axioms interrupted_cut
#print axioms interrupted_first
#print axioms Interrupted.first
#print axioms Interrupted.bounded
#print axioms Interrupted.attempts
#print axioms Interrupted.agree
#print axioms Interrupted.continuation
#print axioms Interrupted.at_call
#print axioms finish
#print axioms classify

end FormLang.Architecture.ServicePilotInterrupted
