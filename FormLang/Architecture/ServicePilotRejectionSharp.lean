import FormLang.Architecture.ServicePilotPollRejected

namespace FormLang.Architecture.ServicePilotRejectionSharp
open ServicePilotPollRejected (Reached front)
open ServicePilotPollStop (Finished plan waits)
open ServicePilotWireCut (Stopped received)
open ServicePilotWireStop (Refused stop)
open ServicePilotMailExamples (serial)
open ServicePilotSerial (transfer)

private theorem ready (i fuel : Nat) :
    transfer (fun _ => 0x21) false i (fuel + 1) = (i + 1, true) := by
  rw [transfer]
  rfl

private theorem closed {bs c log s j} (wire : Stopped 6 serial bs c log [])
    (ref : Refused 6 serial bs c) (done : Finished s c.reason log j) :
    Reached s bs c log [] c j ∧ (front s log).success := by
  obtain ⟨i,eq,_⟩ := id done
  change front s log = _ at eq
  have ok : (front s log).success := by rw [eq]
  refine ⟨⟨ref,wire,?_,List.prefix_refl _,?_,fun _ => ⟨rfl,done,?_⟩,?_⟩,ok⟩
  · rw [eq]
    change stop 6 serial (ServicePilotCutBytes.rxBytes (plan log)) = some c
    rw [plan,ServicePilotCutBytes.rx_ops]
    change stop 6 serial (received log) = some c
    exact ServicePilotStopConverse.recover (ServicePilotCutStability.consumed wire)
      (Nat.le_refl _) (Nat.le_refl _) (by decide)
  · have attempts := wire.attempts
    have same : ServicePilotWireCut.timeoutReads c.reason = (waits c.reason).toNat := by
      cases c.reason <;> rfl
    rw [same] at attempts
    have := done.bound
    omega
  · rw [eq]
    exact ServicePilotCutBytes.tx wire
      (ServicePilotMailStop.realizes ref (Nat.le_refl _) (Nat.le_refl _) (by decide))
  · intro fail
    exact False.elim (Bool.noConfusion (fail.symm.trans ok))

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
  obtain ⟨reached,ok⟩ := closed wire ref (ServicePilotPollStop.realize (.missing p) log)
  exact ⟨_,_,_,[],_,reached,ok,rfl⟩

#print axioms sharp
end FormLang.Architecture.ServicePilotRejectionSharp
