import FormLang.Architecture.ServiceResidentBusDevice
import FormLang.Architecture.ServiceResidentBusTables
import FormLang.Architecture.ServiceResidentDmaRun

namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentDma (run)

/-- In the sequential resident projection, moving the covered stores past
all events preserves both final RAM and the ordered device replies. -/
theorem commute {b m} {ws : List Nat} (h : ServiceResidentPages.Ready b m)
    (covered : ∀ a, Covers ws.reverse a → Written a) (q : List ServiceResidentDma.Event) :
    ServiceResidentDma.run b q (ram m ws) =
      (ram (ServiceResidentDma.run b q m).1 ws, (ServiceResidentDma.run b q m).2) := by
  induction q generalizing m with
  | nil => rfl
  | cons e q ih =>
    cases e with
    | page t v =>
      simp only [run, walk h covered t v, ih (h.after (t,v))]
    | dma r =>
      have ready : ServiceResidentPages.Ready b (Hardware.ServiceDma.step r m).1 :=
        (ServiceResidentDma.history h [.dma r]).1
      simp only [run, device covered r, ih ready]

end FormLang.Architecture.ServiceResidentBus
