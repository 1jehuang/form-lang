import FormLang.Architecture.ServicePilotProbeBoot
import FormLang.Architecture.ServicePilotInterrupted
import FormLang.Architecture.ServicePilotStoppedSession

/-! Both failure paths charge the cut from the supplied startup. Diagnostics
use the returned machine and the next status index, under FailureTail's
terminal assumptions. The bound counts reads, not elapsed time. -/
namespace FormLang.Architecture.ServicePilotProbeStop
open Backend.X64 (XSt)
open Sys.KServiceWindow (Packet)
open ServicePilotProbeBoot (Startup Plan)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotWireWindow (Block Bytes Dialog)
open ServicePilotWirePoll (Status console)
open ServicePilotWireStop (Cut Refused stop)
open ServicePilotWireCut (Stopped)
open ServicePilotPollStop (Finished waits)
open ServicePilotMailExamples (serial)
open ServicePilotMailStop (events)
open ServicePilotSession (exchange)
open ServicePilotCutBytes (rxBytes)
open ServicePilotFinalScan (Output Post)
open ServicePilotRecurring (counter)

structure Failed (ram : BootByteWalk.Bytes) (x : XSt) (p : Plan) (f : Schedule) (plans : Plans)
    (b : XSt) (s : Status) (c : Cut) (j : Nat) (mid y : XSt) (n d : Nat) (o : Output) : Prop where
  run : ServicePilotProbeBoot.Run ram x p f plans (events serial c) b mid y n d
  account : ServicePilotMailStop.Result 6 serial c
  tail : ServicePilotFailureTail.Tail y s j o
  status : o.status = 17
  bounded : j + o.reads ≤ 1664000000

variable {ram : BootByteWalk.Bytes} {x b : XSt} {p : Plan} {s : Status} {c : Cut} {j : Nat}
  {bs unread : Bytes} {log : List Block} {ps : List Packet} {dlg : Dialog}

/-- Charge a recovered refusal without assuming all candidate transfers completed. -/
theorem finish (h : Startup ram x p b) (f : Schedule) (plans : Plans) (s : Status)
    (account : ServicePilotMailStop.Result 6 serial c) (cap : j ≤ 1649000000) :
    ∃ mid y n d o, Failed ram x p f plans b s c j mid y n d o := by
  obtain ⟨mid,y,n,d,r⟩ := h.run f plans (events serial c)
  have t := ServicePilotFailureTail.finish y s j
  exact ⟨mid,y,n,d,_,r,account,t,t.status,Nat.add_le_add cap t.bounded⟩

theorem interrupted (h : Startup ram x p b) (f : Schedule) (plans : Plans)
    (parsed : ServicePilotSession.parsed ps bs dlg) (failure : (exchange s dlg).success = false) :
    ∃ c mid y n d o, stop 6 serial (rxBytes (exchange s dlg).moved) = some c ∧ c.paid <+: ps ∧
      Failed ram x p f plans b s c (exchange s dlg).next mid y n d o := by
  obtain ⟨cut,eq,account,paid,cap⟩ := ServicePilotInterrupted.interrupted_cut parsed failure
  obtain ⟨mid,y,n,d,o,r⟩ := finish h f plans s account cap
  exact ⟨cut,mid,y,n,d,o,eq,paid,r⟩

theorem stopped (h : Startup ram x p b) (f : Schedule) (plans : Plans)
    (refusal : Refused 6 serial bs c) (wire : Stopped 6 serial bs c log unread)
    (poll : Finished s c.reason log j) :
    ∃ mid y n d o, Failed ram x p f plans b s c j mid y n d o := by
  apply finish h f plans s (ServicePilotMailStop.realizes refusal (Nat.le_refl _) (Nat.le_refl _) (by decide))
  have attempts := wire.attempts
  have same : ServicePilotWireCut.timeoutReads c.reason = (waits c.reason).toNat := by
    cases c.reason <;> rfl
  rw [same] at attempts
  have := poll.bound
  omega

theorem Failed.terminal {f : Schedule} {plans : Plans} {mid y : XSt} {n d : Nat} {o : Output}
    (r : Failed ram x p f plans b s c j mid y n d o) :
    Post y 1 (counter mid) 0 (console s j) o := by
  rw [r.run.body.guard]
  exact r.tail.terminal

#print axioms finish
#print axioms interrupted
#print axioms stopped
#print axioms Failed.terminal
end FormLang.Architecture.ServicePilotProbeStop
