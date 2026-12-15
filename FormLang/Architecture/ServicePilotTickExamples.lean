import FormLang.Architecture.ServicePilotTickSuccess
import FormLang.Architecture.ServicePilotTickMaximum

/-! Logical dispatches and receipt only, not hardware timing or paired-image admission. -/
namespace FormLang.Architecture.ServicePilotTickExamples
open Backend.X64 (XSt)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotBootWindow (offered inputsOf port)
open ServicePilotWireWindow (Bytes peer)
open ServicePilotWirePoll (Status Within)
open ServicePilotSession (Session report)
open ServicePilotMailExamples (allSix embedded_calls allSix_calls)
open ServicePilotTickMaximum (full dispatches)
open ServicePilotTickSuccess (Evidence)

theorem twenty {s : Status} (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule)
    (fair : Within s 1000000) (suffix : Bytes) :
    ∃ d w mid y k l o mid' y' n p,
      Session ram x f s (peer 6 allSix ++ suffix) allSix d w mid y k l o ∧
      ServicePilotTickWindow.Run ram x f (full f) (offered allSix) w mid' y' n 20 ∧
      Evidence s d mid' y' y p o ∧ d.unread = suffix ∧ counter y' = 10 ∧ p.status = 16 ∧
      (report y' s d).emitted = "000000000000000a FORM BOOT DONE\n".toUTF8.data.toList := by
  obtain ⟨d,w,mid,y,k,l,o,mid',y',n,e,p,h,r,a,tail,ok,count,receipt⟩ :=
    ServicePilotTickSuccess.execute ram x f (full f) fair (ps := allSix) rfl suffix
  have six : (ServicePilotMailbox.calls port (offered allSix)).length = 6 := allSix_calls
  have ticks := dispatches r.history
  rw [inputsOf, List.length_append, embedded_calls, six] at ticks
  subst e
  rw [six] at count
  refine ⟨d,w,mid,y,k,l,o,mid',y',n,p,h,r,a,tail,count,ok,?_⟩
  rw [receipt, count, ServicePilotReceiptHeader.small 10 (by decide)]
  decide +kernel

#print axioms twenty
end FormLang.Architecture.ServicePilotTickExamples
