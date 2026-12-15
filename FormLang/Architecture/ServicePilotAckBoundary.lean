import FormLang.Architecture.ServicePilotSession
import FormLang.Architecture.ServicePilotStoppedSession

/-! Omitting the sixth echo changes the terminal route, not the committed
work. The two buffered histories share memory, starting machine and trusted
schedule, not a line-status stream. The ready slot is observed at the
refusal, before the terminal wipe. No assumption is made that the last
packet admits a guest call. -/
namespace FormLang.Architecture.ServicePilotAckBoundary
open Backend.X64 (XSt)
open Sys.KServiceWindow (Packet)
open Sys.KServiceMailbox (Device committed committedReceipts)
open ServicePilotHistory (Schedule)
open ServicePilotMailExamples (serial)
open ServicePilotMailbox (calls)
open ServicePilotBootWindow (port offered inputsOf inputs)
open ServicePilotWireWindow (Bytes Block Dialog framed peer loop)
open ServicePilotWireStop (Cut Refused stop)
open ServicePilotMailStop (events final Awaiting)
open ServicePilotWirePoll (Status)
open ServicePilotFinalScan (Output)
open ServicePilotSession (Session)
open ServicePilotStoppedSession (Halt)

def missing (ps : List Packet) (six : ps.length = 6) : Cut :=
  ⟨ps.dropLast,.missing (ps.getLast (List.ne_nil_of_length_pos (by omega)))⟩

private theorem peer_snoc (n : Nat) (qs : List Packet) (p : Packet) :
    peer n (qs ++ [p]) = (peer n qs ++ framed p) ++ [(n-qs.length-1).toUInt8] := by
  induction qs generalizing n with
  | nil => rfl
  | cons q qs ih =>
    rw [List.cons_append,peer,ih,peer,List.length_cons,Nat.add_comm _ 1,← Nat.sub_sub]
    simp only [List.append_assoc,List.cons_append]

variable {ps : List Packet}

/-- The five released packets form a window, and the rest is exactly a
complete request frame with no byte following it. -/
theorem omitted (six : ps.length = 6) :
    Refused 6 serial (peer 6 ps).dropLast (missing ps six) ∧
    stop 6 serial (peer 6 ps).dropLast = some (missing ps six) ∧
    loop 6 serial (peer 6 ps).dropLast = none ∧ (missing ps six).paid = ps := by
  let p := ps.getLast (List.ne_nil_of_length_pos (by omega))
  have join : ps.dropLast ++ [p] = ps := List.dropLast_concat_getLast _
  obtain ⟨_,ex⟩ := ServicePilotBootWindow.exchange six
  obtain ⟨t,front,_⟩ := ex.window.cut (ps.length-1)
  rw [← List.dropLast_eq_take] at front
  have ref : Refused 6 serial (peer 6 ps).dropLast (missing ps six) := by
    refine ⟨?_,_,t,framed p,front,?_,?_⟩
    · change ps.dropLast.length < 6
      rw [List.length_dropLast,six]; decide
    · change (peer 6 ps).dropLast = peer 6 ps.dropLast ++ framed p
      have src := congrArg (fun qs => (peer 6 qs).dropLast) join.symm
      exact src.trans (by rw [peer_snoc,List.dropLast_concat])
    · have frame := Sys.KServiceFraming.roundtrip p.val [] p.property
      rw [List.append_nil] at frame
      exact frame
  have cut := ServicePilotStopConverse.recover ref (Nat.le_refl _) (Nat.le_refl _) (by decide)
  exact ⟨ref,cut,(ServicePilotWireStop.sound cut (Nat.le_refl _) (Nat.le_refl _) (by decide)).1,join⟩

/-- The actual stopped mailbox trace lacks only the release of ticket zero.
Its outstanding payload is the last committed receipt of the full session,
including when that receipt is a rejection or cancellation. -/
structure Boundary (ps : List Packet) (c : Cut) (d : Dialog) : Prop where
  paid : c.paid = ps
  release : offered ps = events serial c ++ [.release false 0]
  log : committed port (events serial c) = committed port (offered ps)
  calls : calls port (events serial c) = calls port (offered ps)
  inputs : inputsOf (events serial c) = inputs ps
  words : (final serial c).words = d.words
  exhausted : (final serial c).words.slots.toNat = 0 ∧ (final serial c).words.aSlots.toNat = 0
  awaiting : Awaiting (final serial c) ((committedReceipts port (offered ps)).drop 5)

variable {ram : BootByteWalk.Bytes} {x w mid y w' mid' y' : XSt} {f : Schedule} {s t : Status}
  {bs unread : Bytes} {d : Dialog} {c : Cut} {log : List Block} {j k l a b : Nat} {o p : Output}

/-- For any such histories the same invocations reach the same raw returns
in the same guest step counts. The stopped route fails unconditionally,
even if the full session succeeded. -/
theorem agree (h : Session ram x f s bs ps d w mid y k l o)
    (r : Halt ram x f t (peer 6 ps).dropLast c log unread j w' mid' y' a b p) :
    c = missing ps h.wire.1 ∧ Boundary ps c d ∧
    (w' = w ∧ mid' = mid ∧ y' = y ∧ a = k ∧ b = l) ∧ p.status = 17 := by
  obtain ⟨_,cut,_,paid⟩ := omitted h.wire.1
  obtain rfl := Option.some.inj (r.cut.symm.trans cut)
  have release := ServicePilotMailStop.schedule serial (missing ps h.wire.1)
  simp only [paid,h.wire.1] at release
  have log := r.account.log
  have calls := r.account.calls
  have words := r.account.words
  rw [paid] at log calls words
  have same := words.trans (congrArg Device.words h.machine.protocol.final)
  refine ⟨rfl,?_,r.machine.agree h.machine.toPrefix calls,r.tail.status⟩
  refine ⟨paid,release,log,calls,congrArg (_ ++ ·) calls,same,?_,?_⟩
  · rw [same]; exact h.machine.protocol.exhausted
  · have held := r.account.state
    simp only [committedReceipts,log] at held
    simp only [missing,List.length_dropLast,h.wire.1] at held
    exact held

/-- Both routes are realizable for every six packets. They share all three
raw machine witnesses and both step counts, but have different exits. -/
theorem realize (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (six : ps.length = 6) :
    ∃ s t d log unread j w mid y k l o p,
      Session ram x f s (peer 6 ps) ps d w mid y k l o ∧
      Halt ram x f t (peer 6 ps).dropLast (missing ps six) log unread j w mid y k l p ∧
      Boundary ps (missing ps six) d ∧ o.status = 16 ∧ p.status = 17 := by
  obtain ⟨d,w,mid,y,k,l,o,h,_,ok,_⟩ := ServicePilotSession.execute ram x f
    (ServicePilotWirePoll.immediate 999999) six []
  rw [List.append_nil] at h
  obtain ⟨t,log,unread,j,w',mid',y',a,b,p,r,_⟩ :=
    ServicePilotStoppedSession.realize ram x f (omitted six).2.1
  obtain ⟨_,boundary,⟨rfl,rfl,rfl,rfl,rfl⟩,failed⟩ := agree h r
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h,r,boundary,ok,failed⟩

#print axioms omitted
#print axioms agree
#print axioms realize

end FormLang.Architecture.ServicePilotAckBoundary
