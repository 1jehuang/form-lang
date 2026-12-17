import FormLang.Architecture.ServiceResidentCustodyWitness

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

/-- Successful capture in the fixed 64-bit resident projection. -/
theorem success {b : Visit} {h m w n first bs tape ram cpu plan x}
    (start : start? b.header b.initial = some (h,m))
    (proof : Verified h m b.turns w n (first :: bs) tape)
    (boot : Startup.Run ram cpu plan x) (ie : Bool) (tail : Status) (irq : Mask.Supply) (f : Controller.Inputs) :
    ∃ c : Capture, Live b c ∧ c.ram = ram ∧ c.cpu = cpu ∧ c.plan = plan ∧ c.origin = x ∧
      c.ie = ie ∧ c.data = offered tape.input tail ∧ c.irq = irq ∧ c.f = f ∧ c.log = tape.entries ∧
      ∃ t z, c.dst = .exit true t z ∧ t.sent = tape.output ∧ Roundtrip.Erased true t z := by
  obtain ⟨k, _, ready⟩ := (Fulfill.guarantee boot proof).ready tail irq
  obtain ⟨r, active, _, reached⟩ := (ready ie).2 _ (Relay.count k)
  obtain ⟨v, s, j, y, rfl, _, run⟩ := reached
  obtain ⟨rows, last, legs, t, z, path, receipt⟩ := run f
  let q := List.replicate k Pulse.cpu
  let c : Capture := ⟨ram, cpu, plan, x, ie, fun _ => 0x21, offered tape.input tail, irq,
    q, (Nonce.Shared.traffic x q).2, v, h, first, s, j, y, f, rows, last, legs, .exit true t z⟩
  refine ⟨c, ⟨boot, active, path, tape, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    receipt.records, t, z, rfl, receipt.emitted, receipt.erased⟩
  · rw [(start_iff.mp start).2.1]
    exact proof.forecast
  · exact Conform.overlap_iff.mpr receipt.paid.evidence.compared

#print axioms success

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
