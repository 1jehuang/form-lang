import FormLang.Architecture.ServicePilotPollRejected

namespace FormLang.Architecture.ServicePilotRejectionSharp
open ServicePilotPollRejected (Reached front)
open ServicePilotPollStop (plan waits)
open ServicePilotWireStop (Refused)
open ServicePilotMailExamples (serial)
open ServicePilotSerial (transfer)

private theorem ready (i fuel : Nat) :
    transfer (fun _ => 0x21) false i (fuel + 1) = (i + 1, true) := by
  rw [transfer]
  rfl

/-- The last missing echo needs another byte on a ready stream, but a
failed receive closes the same cut without extending the input. -/
theorem sharp : ∃ bs, bs.length = 1625 ∧
    ServicePilotPollRejected.NeedsByte (fun _ => 0x21) bs ∧
    ∃ s c log unread j, Reached s bs c log unread c j ∧ (front s log).success ∧ waits c.reason := by
  obtain ⟨bs,ps,p,log,wire,_,size⟩ := ServicePilotSerialSupply.sharp
  have ref : Refused 6 serial bs ⟨ps,.missing p⟩ := by
    rw [wire.input,List.append_nil]
    exact ServicePilotCutStability.consumed wire
  refine ⟨bs,size,⟨_,_,[],_,_,ref,wire,rfl,ServicePilotWirePoll.always_ready 999999 0 (plan log),
    ready _ 999999⟩,?_⟩
  obtain ⟨reached,ok⟩ := ServicePilotPollRejected.of_finished ref wire (ServicePilotPollStop.realize (.missing p) log)
  exact ⟨_,_,_,[],_,reached,ok,rfl⟩

#print axioms sharp
end FormLang.Architecture.ServicePilotRejectionSharp
