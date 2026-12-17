import FormLang.Architecture.ServiceResidentCustodySuccess

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)
/-- Full successful capture in the fixed 64-bit resident projection. -/
def Complete (b : Visit) (tape : Stream.Trace) : Prop :=
  ∀ (ram : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) (ie : Bool)
    (tail : Status) (irq : Mask.Supply) (f : Controller.Inputs),
    ∃ c : Capture, Live b c ∧ c.ram = ram ∧ c.cpu = cpu ∧ c.plan = plan ∧ c.ie = ie ∧
      c.data = offered tape.input tail ∧ c.irq = irq ∧ c.f = f ∧ c.log = tape.entries ∧
      ∃ t z, c.dst = .exit true t z ∧ t.sent = tape.output ∧ Roundtrip.Erased true t z

theorem complete {b : Visit} {h m w n first bs tape}
    (start : start? b.header b.initial = some (h,m))
    (proof : Verified h m b.turns w n (first :: bs) tape) : Complete b tape := by
  intro ram cpu plan ie tail irq f
  obtain ⟨x, boot⟩ := Startup.boot ram cpu plan
  obtain ⟨c, live, hr, hc, hp, _, rest⟩ := success start proof boot ie tail irq f
  exact ⟨c, live, hr, hc, hp, rest⟩

theorem Complete.observe {b : Visit} {tape : Stream.Trace} (r : Complete b tape) {ps es}
    (tail : Observed ps es) (ram : BootByteWalk.Bytes) (cpu : XSt)
    (plan : ServicePilotProbeBoot.Plan) (ie : Bool) (rest : Status) (irq : Mask.Supply)
    (f : Controller.Inputs) : Observed (.boot b :: ps) (owned b.slot tape.entries ++ es) := by
  obtain ⟨c, live, _, _, _, _, _, _, _, log, _⟩ := r ram cpu plan ie rest irq f
  simpa only [List.take_length, log] using Observed.boot live c.log.length tail

#print axioms complete
#print axioms Complete.observe

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
