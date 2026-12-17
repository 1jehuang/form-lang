import FormLang.Architecture.ServiceResidentConformReceipt
namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant
open Sys.KResident (History owned)
open Sys.KResident.Review (Book view Exchange)
open Sys.KServiceRecovery (Job price)
private theorem untouched {s f r t i} (step : Sys.KServiceSession.Step s f r t)
    (ne : i ≠ f.owner) : t i = s i := by
  cases step with
  | malformed => rfl
  | decoded ok _ => simp [Sys.KTrace.update, (Frame.bounds ok).1, ne]

variable {ram : BootByteWalk.Bytes} {x : XSt} {h : Header} {f : Controller.Inputs}
variable {st d : Status} {actual : List Entry} {k : Nat}

theorem unrelated {e : Entry} {row : Row}
    (o : Bootstrap.Occurrence ram x h f st d 0 (bank h.accounts) actual k e row)
    (i : Nat) (hi : i < 16) (ne : i ≠ e.frame.owner) :
    let a := Admission.account Admission.bankLayout row.input i
    Admission.account Admission.bankLayout row.sel i = a ∧
    Admission.account Admission.bankLayout row.report.charged i = a ∧
    Admission.account Admission.bankLayout row.report.pub i = a := by
  obtain ⟨_, a⟩ := o.attempt
  obtain ⟨_, _, delivery⟩ := a.job.settled.projected
  rw [← o.record] at ne
  have input := (a.before.live.held i hi).symm
  have after := (untouched a.ledger.1 ne).trans input
  exact ⟨(delivery.before.held i hi).trans input,
    (a.job.settled.entered.1 i hi).trans after, (a.job.source.accounts i hi).trans after⟩

#print axioms unrelated

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
