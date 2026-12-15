import FormLang.Architecture.ServicePilotProbeResult

namespace FormLang.Architecture.ServicePilotProbeResult
open Backend.X64 (XSt)
open Sys.KServiceWindow (Packet)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotProbeBoot (Plan)
open ServicePilotWireWindow (Bytes Dialog peer)
open ServicePilotWirePoll (Status)
open ServicePilotFinalScan (Output)

variable {ram : BootByteWalk.Bytes} {x b mid y : XSt} {p : Plan} {f : Schedule}
  {plans : Plans} {s : Status} {bs : Bytes} {dlg : Dialog} {ps : List Packet}
  {n a : Nat} {o : Output}

/-- Only the parse certificates depend on the unread bytes. -/
theorem Result.suffix (r : Result ram x p b f plans s bs dlg ps mid y n a o) (tail : Bytes) :
    Result ram x p b f plans s (peer 6 ps ++ tail) {dlg with unread := tail} ps mid y n a o := by
  have wire := r.wire.suffix tail
  refine ⟨wire, r.protocol, ?_, r.interrupted, r.terminal, r.bounded, r.success⟩
  intro sent
  obtain ⟨run, c⟩ := r.completed sent
  exact ⟨run, {c with wire := wire}⟩

theorem Result.append (r : Result ram x p b f plans s bs dlg ps mid y n a o) (tail : Bytes) :
    Result ram x p b f plans s (bs ++ tail) {dlg with unread := dlg.unread ++ tail} ps mid y n a o := by
  rw [r.wire.2.2.1, List.append_assoc]
  exact r.suffix (dlg.unread ++ tail)

#print axioms Result.suffix
#print axioms Result.append
end FormLang.Architecture.ServicePilotProbeResult
