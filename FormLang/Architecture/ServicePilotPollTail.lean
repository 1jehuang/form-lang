import FormLang.Architecture.ServicePilotPumpFailure
import FormLang.Architecture.ServicePilotFailureTail

/-! Conditional on Tail at the pump stop index. Count reads and OUT bytes,
not cycles or delivery. No history relating the machine to the plan is assumed. -/
namespace FormLang.Architecture.ServicePilotPollTail
open Backend.X64 (XSt)
open ServicePilotFinalScan (Output)
open ServicePilotWirePoll (ByteOp cutStatus pump pump_error_cut pump_silence_cut console)
open ServicePilotFailureTail (Tail finish report failureBytes)

variable {y : XSt} {o : Output}

theorem error_cut (pre : List ByteOp) (bad : ByteOp) (rest : List ByteOp)
    (h : Tail y (cutStatus pre.length 0x23)
      (pump (cutStatus pre.length 0x23) 1000000 0 (pre ++ bad :: rest)).next o) :
    pump (cutStatus pre.length 0x23) 1000000 0 (pre ++ bad :: rest) =
      ⟨pre.length+1,false,pre⟩ ∧
    console (cutStatus pre.length 0x23) (pre.length+1) = (fun _ => true) ∧
    o.status = 17 ∧ o.reads = 15 ∧
    (report y (cutStatus pre.length 0x23) (pre.length+1)).success = true ∧
    (report y (cutStatus pre.length 0x23) (pre.length+1)).emitted = failureBytes := by
  have stop := pump_error_cut 999999 0 pre bad rest 0x23 (by decide +kernel)
  simp only [Nat.zero_add] at stop
  rw [stop] at h
  have line : console (cutStatus pre.length 0x23) (pre.length+1) = (fun _ => true) := by
    funext k
    rw [console,cutStatus,ite_eq_right (by omega)]
    rfl
  have same : report y (cutStatus pre.length 0x23) (pre.length+1) = report y (fun _ => 0x21) 0 := by
    apply congrArg (ServicePilotReceiptHeader.diagnostic y false)
    rw [line]
    funext k; rw [console]; decide +kernel
  have ref := finish y (fun _ => 0x21) 0
  have obs := ServicePilotFailureTail.always_ready y 0
  refine ⟨stop,line,h.status,?_,?_⟩
  · rw [← h.reads,same,ref.reads]
    exact obs.2.1
  · rw [same]
    exact ⟨ref.full.mp obs.2.2,obs.2.2⟩

theorem silence_cut (pre : List ByteOp) (bad : ByteOp) (rest : List ByteOp)
    (h : Tail y (cutStatus pre.length 0)
      (pump (cutStatus pre.length 0) 1000000 0 (pre ++ bad :: rest)).next o) :
    pump (cutStatus pre.length 0) 1000000 0 (pre ++ bad :: rest) =
      ⟨pre.length+1000000,false,pre⟩ ∧
    console (cutStatus pre.length 0) (pre.length+1000000) = (fun _ => false) ∧
    o.status = 17 ∧ o.reads = 1000000 ∧
    (report y (cutStatus pre.length 0) (pre.length+1000000)).success = false ∧
    (report y (cutStatus pre.length 0) (pre.length+1000000)).emitted = [] := by
  have stop := pump_silence_cut 999999 0 pre bad rest
  simp only [Nat.zero_add] at stop
  rw [stop] at h
  have line : console (cutStatus pre.length 0) (pre.length+1000000) = (fun _ => false) := by
    funext k
    rw [console,cutStatus,ite_eq_right (by omega)]
    rfl
  have same : report y (cutStatus pre.length 0) (pre.length+1000000) = report y (fun _ => 0) 0 := by
    apply congrArg (ServicePilotReceiptHeader.diagnostic y false)
    rw [line]
    funext k; rw [console]; decide +kernel
  have ref := finish y (fun _ => 0) 0
  have obs := ServicePilotFailureTail.never_ready y 0
  refine ⟨stop,line,h.status,?_,?_⟩
  · rw [← h.reads,same,ref.reads]
    exact obs.2.1
  · rw [same]
    exact obs.2.2

#print axioms error_cut
#print axioms silence_cut

end FormLang.Architecture.ServicePilotPollTail
