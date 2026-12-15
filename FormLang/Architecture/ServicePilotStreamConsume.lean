import FormLang.Architecture.ServicePilotProbeStream

namespace FormLang.Architecture.ServicePilotProbeStream
open Backend.X64 (XSt)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotMailExamples (serial)
open ServicePilotProbeBoot (Plan)
open ServicePilotWireWindow (Bytes loop)
open ServicePilotWirePoll (Status)
open ServicePilotSession (plan)
open ServicePilotCutBytes (rxBytes rx_ops)
open ServicePilotFinalScan (Output)
open ServicePilotBootWindow (offered)

variable {ram : BootByteWalk.Bytes} {x b mid y : XSt} {p : Plan} {f : Schedule} {plans : Plans}
  {s : Status} {bs : Bytes} {r : ServicePilotWirePoll.Result} {n d : Nat} {o : Output}

theorem Result.consumed (h : Result ram x p b f plans s bs r mid y n d o) (ok : r.success) :
    ∃ dlg ps, ServicePilotSession.parsed ps (rxBytes r.moved) dlg ∧ dlg.unread = [] ∧
      ServicePilotProbeBoot.Run ram x p f plans (offered ps) b mid y n d := by
  obtain ⟨dlg,ps,rfl,run,c⟩ := h.completed ok
  have input : rxBytes (plan dlg) = ServicePilotWireWindow.peer 6 ps := by
    rw [plan,rx_ops,c.wire.2.2.2,← (ServicePilotWireCut.released c.protocol.window 6 []).1]
    rfl
  have replay := c.wire.suffix []
  rw [List.append_nil] at replay
  rw [c.moved,input]
  exact ⟨_,ps,replay,rfl,run⟩

theorem Result.serial_iff (h : Result ram x p b f plans s bs r mid y n d o) :
    r.success = true ↔ (loop 6 serial (rxBytes r.moved)).isSome = true := by
  constructor
  · intro ok
    obtain ⟨_,_,wire,_,_⟩ := h.consumed ok
    rw [wire.2.1]
    rfl
  · intro parsedOk
    cases ok : r.success with
    | true => rfl
    | false =>
      obtain ⟨_,cut,_⟩ := h.failure ok
      rw [(ServicePilotWireStop.sound cut (Nat.le_refl _) (Nat.le_refl _) (by decide)).1] at parsedOk
      contradiction

#print axioms Result.consumed
#print axioms Result.serial_iff
end FormLang.Architecture.ServicePilotProbeStream
