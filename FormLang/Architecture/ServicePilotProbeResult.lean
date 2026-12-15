import FormLang.Architecture.ServicePilotProbeSession
import FormLang.Architecture.ServicePilotProbeStop

/-! Classify the result for every status stream when the peer bytes describe
a complete six-packet dialogue. Parsing describes a candidate conversation,
not an assertion that the guest received the suffix or the UART was ready.
A short transfer charges exactly the prefix determined by the actual RX
bytes. A completed exchange can still time out during the diagnostic. -/
namespace FormLang.Architecture.ServicePilotProbeResult
open Backend.X64 (XSt)
open Sys.KServiceWindow (Packet)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotProbeBoot (Startup Plan)
open ServicePilotBootWindow (offered Exchange)
open ServicePilotMailExamples (serial)
open ServicePilotWireWindow (Bytes Dialog loop)
open ServicePilotWireStop (stop)
open ServicePilotWirePoll (Status)
open ServicePilotCutBytes (rxBytes)
open ServicePilotSession (parsed exchange report after Completed)
open ServicePilotFinalScan (Post Output)
open ServicePilotReceiptHeader (message)
open ServicePilotRecurring (counter)

variable {ram : BootByteWalk.Bytes} {x b : XSt} {p : Plan} {bs : Bytes} {d : Dialog}

structure Result (ram : BootByteWalk.Bytes) (x : XSt) (p : Plan) (b : XSt)
    (f : Schedule) (plans : Plans) (s : Status) (bs : Bytes) (d : Dialog)
    (ps : List Packet) (mid y : XSt) (n a : Nat) (o : Output) : Prop where
  wire : parsed ps bs d
  protocol : Exchange ps d.words
  completed : (exchange s d).success →
    ServicePilotProbeBoot.Run ram x p f plans (offered ps) b mid y n a ∧ Completed s bs ps d mid y o
  interrupted : (exchange s d).success = false →
    ∃ c, stop 6 serial (rxBytes (exchange s d).moved) = some c ∧ c.paid <+: ps ∧
      ServicePilotProbeStop.Failed ram x p f plans b s c (exchange s d).next mid y n a o
  terminal : Post y 1 (counter mid) (exchange s d).success.toNat (after s d) o
  bounded : (exchange s d).next + o.reads ≤ 1681000000
  success : o.status = 16 ↔ (exchange s d).success ∧
    (report y s d).emitted = message true (counter y)

private theorem protocol (h : loop 6 serial bs = some d) :
    ∃ ps, parsed ps bs d ∧ Exchange ps d.words := by
  obtain ⟨ps,rs,six,win,src,log⟩ := ServicePilotWireWindow.sound h (Nat.le_refl _)
    (Nat.le_refl _) (by decide)
  obtain ⟨u,ex⟩ := ServicePilotBootWindow.exchange six
  obtain ⟨rfl,rfl⟩ := win.unique ex.window
  exact ⟨ps,⟨six,h,src,log⟩,ex⟩

theorem run (h : Startup ram x p b) (f : Schedule) (plans : Plans) (s : Status)
    (ok : loop 6 serial bs = some d) : ∃ ps mid y n a o,
      Result ram x p b f plans s bs d ps mid y n a o := by
  obtain ⟨ps,wire,ex⟩ := protocol ok
  cases sent : (exchange s d).success with
  | true =>
    obtain ⟨mid,y,n,a,o,r,c⟩ := ServicePilotProbeSession.finish h f plans wire ex sent
    refine ⟨ps,mid,y,n,a,o,wire,ex,fun _ => ⟨r,c⟩,?_,?_,c.bounded,?_⟩
    · simp [sent]
    · rw [sent]; exact c.terminal
    · exact ⟨fun h => ⟨sent,c.receipt.mp h⟩, fun h => c.receipt.mpr h.2⟩
  | false =>
    obtain ⟨c,mid,y,n,a,o,cut,paid,bad⟩ := ServicePilotProbeStop.interrupted h f plans wire sent
    refine ⟨ps,mid,y,n,a,o,wire,ex,?_,fun _ => ⟨c,cut,paid,bad⟩,?_,?_,?_⟩
    · simp [sent]
    · rw [sent]; exact bad.terminal
    · exact Nat.le_trans bad.bounded (by decide)
    · simp [sent,bad.status]

/-- No supplied success, probe return, payload list, or readiness witness. -/
theorem execute (ram : BootByteWalk.Bytes) (x : XSt) (p : Plan) (f : Schedule)
    (plans : Plans) (s : Status) (ok : loop 6 serial bs = some d) :
    ∃ b ps mid y n a o, Startup ram x p b ∧ Result ram x p b f plans s bs d ps mid y n a o := by
  obtain ⟨b,h⟩ := ServicePilotProbeBoot.boot ram x p
  obtain ⟨ps,mid,y,n,a,o,r⟩ := run h f plans s ok
  exact ⟨b,ps,mid,y,n,a,o,h,r⟩

#print axioms run
#print axioms execute
end FormLang.Architecture.ServicePilotProbeResult
