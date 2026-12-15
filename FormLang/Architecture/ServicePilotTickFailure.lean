import FormLang.Architecture.ServicePilotTickWindow
import FormLang.Architecture.ServicePilotTickAgreement
import FormLang.Architecture.ServicePilotStoppedSession
import FormLang.Architecture.ServicePilotInterrupted

/-! Replay the admitted calls under mixed timer plans. The wire failure and
its status cursor come from the original session, not from a timer. -/
namespace FormLang.Architecture.ServicePilotTickFailure
open Backend.X64 (XSt)
open Sys.KService Sys.KServiceMailbox
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotTickWindow (from_reset)
open ServicePilotBootWindow (Prefix)
open ServicePilotRecurring (counter)
open ServicePilotFailureTail (Tail report)
open ServicePilotFinalScan (Output)
open ServicePilotWirePoll (Status console)
open ServicePilotMailStop (events)
open ServicePilotMailExamples (serial)
open ServicePilotSession (exchange)

def Replay (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (plans : Plans)
    (es : List Event) (w y : XSt) (s : Status) (j : Nat) (o : Output) (cap : Nat) : Prop :=
  ∃ mid' y' n d p, ServicePilotTickWindow.Run ram x f plans es w mid' y' n d ∧ Tail y' s j p ∧
    counter y' = counter y ∧ report y' s j = report y s j ∧
    (p.reads, p.status) = (o.reads, o.status) ∧ (∀ q, q < 16 → p.out.r q = o.out.r q) ∧
    p.status = 17 ∧ j + p.reads ≤ cap

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {j k l : Nat} {o : Output}

theorem transport {es : List Event} {cap : Nat}
    (machine : Prefix ram x f es w mid y k l) (tail : Tail y s j o)
    (bound : j + o.reads ≤ cap) (plans : Plans) : Replay ram x f plans es w y s j o cap := by
  obtain ⟨mid',y',n,d,r⟩ := from_reset machine.reset machine.initial f plans es
  have same := r.count.trans machine.count.symm
  have fresh := ServicePilotFailureTail.finish y' s j
  obtain ⟨obs,regs⟩ := fresh.terminal.agree tail.terminal
  refine ⟨mid',y',n,d,_,r,fresh,same,?_,obs,regs,fresh.status,?_⟩
  · have diag := (ServicePilotTickAgreement.terminal same 1 4 0 (console s j)).2.2
    have failed : ServicePilotFinalScan.successRoute 1 4 0 = false := by
      rw [ServicePilotFinalScan.successRoute,tail.route]; rfl
    rw [failed] at diag
    exact diag
  · rw [(Prod.mk.inj obs).1]
    exact bound

variable {c : ServicePilotWireStop.Cut} {bs : ServicePilotWireWindow.Bytes}

theorem stopped {log unread}
    (h : ServicePilotStoppedSession.Halt ram x f s bs c log unread j w mid y k l o)
    (plans : Plans) : Replay ram x f plans (events serial c) w y s j o 1664000000 :=
  transport h.machine h.tail h.bounded.2 plans

theorem interrupted {ps d}
    (h : ServicePilotInterrupted.Interrupted ram x f s bs ps d c w mid y k l o)
    (plans : Plans) :
    Replay ram x f plans (events serial c) w y s (exchange s d).next o 1664000000 :=
  transport h.machine h.tail h.bounded.2 plans

#print axioms transport
#print axioms stopped
#print axioms interrupted
end FormLang.Architecture.ServicePilotTickFailure
