import FormLang.Architecture.ServicePilotTickHistory
import FormLang.Architecture.ServicePilotReceiptHeader

/-! Modeled observations only: neither raw memory nor execution timing must agree. -/
namespace FormLang.Architecture.ServicePilotTickAgreement
open Backend.X64 Sys.KService
open ServicePilotRecurring (counter)
open ServicePilotTickHistory (Chain)
open ServicePilotTickReady (Ready)

/-- RAM, schedules, starting indices and charge plans may differ independently. -/
theorem agree {ram ram' f g plans plans' i j x x' qs rs ts y z k d l e}
    (h : Chain ram f plans i x qs rs y k d) (t : Chain ram' g plans' j x' qs ts z l e)
    (r : Ready ram x) (r' : Ready ram' x') (bounded : counter x < W64)
    (same : counter x = counter x') : rs = ts ∧ counter y = counter z := by
  have a := (h.result r bounded).1
  have b := (t.result r' (same ▸ bounded)).1
  exact ⟨a.answers.trans b.answers.symm, by rw [a.count, b.count, same]⟩

/-- With common route inputs and readiness stream, the modeled exit observations
and complete diagnostic traces depend on no other part of the incoming states. -/
theorem terminal {y z : XSt} (same : counter y = counter z) (boot calls serial : Nat)
    (ready : Nat → Bool) :
    let o := ServicePilotFinalScan.run y boot calls serial ready
    let p := ServicePilotFinalScan.run z boot calls serial ready
    let success := ServicePilotFinalScan.successRoute boot calls serial
    (o.reads, o.status) = (p.reads, p.status) ∧ (∀ q, q < 16 → o.out.r q = p.out.r q) ∧
      ServicePilotReceiptHeader.diagnostic y success ready =
        ServicePilotReceiptHeader.diagnostic z success ready := by
  intro o p success
  have obs := (ServicePilotFinalScan.terminal y boot calls serial ready).agree
    (ServicePilotFinalScan.terminal z boot calls serial ready)
  refine ⟨obs.1, obs.2, ?_⟩
  unfold counter at same
  unfold ServicePilotReceiptHeader.diagnostic
  rw [ServicePilotReceiptHeader.loaded_eq, ServicePilotReceiptHeader.loaded_eq, same]

#print axioms agree
#print axioms terminal
end FormLang.Architecture.ServicePilotTickAgreement
