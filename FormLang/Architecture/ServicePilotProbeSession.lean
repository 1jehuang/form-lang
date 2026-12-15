import FormLang.Architecture.ServicePilotProbeBoot
import FormLang.Architecture.ServicePilotSession
import FormLang.Architecture.ServicePilotTickMaximum

/-! Direct post-probe session. The diagnostic and scan use the counters from
the charged history, not from a second, uninterrupted reference boot. The
volatile mailbox, C-return and completing-port projections of Session still
apply. In particular a count of polls is not a time bound. -/
namespace FormLang.Architecture.ServicePilotProbeSession
open Backend.X64 (XSt)
open Sys.KServiceWindow (Packet)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotProbeBoot (Plan Startup)
open ServicePilotBootWindow (offered inputsOf port)
open ServicePilotRecurring (counter)
open ServicePilotWireWindow (Bytes peer Dialog)
open ServicePilotWirePoll (Status Within)
open ServicePilotSession (parsed exchange Completed report)
open ServicePilotReceiptHeader (message)
open ServicePilotMailExamples (allSix embedded_calls allSix_calls)
open ServicePilotTickMaximum (full dispatches)

variable {ram : BootByteWalk.Bytes} {x b : XSt} {p : Plan} {s : Status}
  {ps : List Packet} {bs : Bytes} {d : Dialog}

/-- Diagnostic timeout remains possible after a completed wire exchange. -/
theorem finish (h : Startup ram x p b) (f : Schedule) (plans : Plans)
    (wire : parsed ps bs d) (protocol : ServicePilotBootWindow.Exchange ps d.words)
    (sent : (exchange s d).success) :
    ∃ mid y n a o, ServicePilotProbeBoot.Run ram x p f plans (offered ps) b mid y n a ∧
      Completed s bs ps d mid y o := by
  obtain ⟨mid,y,n,a,r⟩ := h.run f plans (offered ps)
  exact ⟨mid,y,n,a,_,r,ServicePilotSession.complete (y := y) wire protocol r.body.guard sent⟩

theorem execute (h : Startup ram x p b) (f : Schedule) (plans : Plans)
    (fair : Within s 1000000) (six : ps.length = 6) (suffix : Bytes) :
    ∃ d mid y n a o, ServicePilotProbeBoot.Run ram x p f plans (offered ps) b mid y n a ∧
      Completed s (peer 6 ps ++ suffix) ps d mid y o ∧ d.unread = suffix ∧
      o.status = 16 ∧ (report y s d).emitted = message true (counter y) := by
  obtain ⟨d,wire,protocol,ok,tail⟩ := ServicePilotSession.peer_window fair six suffix
  obtain ⟨mid,y,n,a,o,r,c⟩ := finish h f plans wire protocol ok
  exact ⟨d,mid,y,n,a,o,r,c,tail,c.success r.body.guard fair⟩

/-- Both startup dispatches plus two in each of the ten ordinary calls.
Neither successful probe increments the receipt. -/
theorem twenty_two (ram : BootByteWalk.Bytes) (x : XSt) (p : Plan) (f : Schedule)
    (fair : Within s 1000000) (suffix : Bytes) :
    ∃ b d mid y n o, ServicePilotProbeBoot.Run ram x p f (full f) (offered allSix) b mid y n 20 ∧
      Completed s (peer 6 allSix ++ suffix) allSix d mid y o ∧ d.unread = suffix ∧
      counter y = 10 ∧ o.status = 16 ∧
      (report y s d).emitted = "000000000000000a FORM BOOT DONE\n".toUTF8.data.toList := by
  obtain ⟨b,start⟩ := ServicePilotProbeBoot.boot ram x p
  obtain ⟨d,mid,y,n,a,o,r,c,tail,ok,receipt⟩ := execute start f (full f) fair (ps := allSix) rfl suffix
  have six : (ServicePilotMailbox.calls port (offered allSix)).length = 6 := allSix_calls
  have ticks := dispatches r.body.history
  rw [inputsOf, List.length_append, embedded_calls, six] at ticks
  subst a
  have count := r.body.count
  rw [six] at count
  refine ⟨b,d,mid,y,n,o,r,c,tail,count,ok,?_⟩
  rw [receipt,count,ServicePilotReceiptHeader.small 10 (by decide)]
  decide +kernel

#print axioms finish
#print axioms execute
#print axioms twenty_two
end FormLang.Architecture.ServicePilotProbeSession
