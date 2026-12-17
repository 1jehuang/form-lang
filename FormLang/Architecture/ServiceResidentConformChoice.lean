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

variable {ram : BootByteWalk.Bytes} {x : XSt} {st d : Status} {h : Header}
variable {f : Controller.Inputs} {actual : List Entry}

/-- Decision and reset evidence in the fixed 64-bit resident projection. -/
theorem decision {e : Entry} {row : Row} {i : Nat} {job : Job}
    (o : Bootstrap.Occurrence ram x h f st d 0 (bank h.accounts) actual i e row)
    (packet : e.frame = job.f)
    (held : Admission.account Admission.bankLayout row.sel e.frame.owner = job.a) :
    (job.q.cancel = true → Issue.choice row.sel e = .cancel ∧ e.response = .cancelled) ∧
    (job.q.cancel = false → Issue.choice row.sel e = .run job.q ∧
      Reclaim.Reclaimed ram (f i) e job.q row.report.charged row.report.target.cpu
        row.report.result row.report.service) := by
  obtain ⟨_, a⟩ := o.attempt
  rw [Nat.zero_add] at a
  have record := o.record
  subst e
  obtain ⟨epoch, room, fuel⟩ := job.ready
  have valid : ¬ (job.q.epoch = Admission.bankLayout.terminal ∨ job.q.epoch ≠ job.a.epoch) :=
    not_or_intro (epoch ▸ Nat.ne_of_lt room) (fun ne => ne epoch)
  have pick : Issue.choice row.sel row.entry =
      Admission.decideRow Admission.bankLayout job.a (some job.q) := by
    unfold Issue.choice Admission.choose
    rw [held, Admission.parsed a.job.settled.issue.parsed.row, packet, job.decoded]
  constructor
  · intro cancel
    have c : Issue.choice row.sel row.entry = .cancel := by
      rw [pick, Admission.decideRow, ite_eq_right valid, ite_eq_left cancel]
    have resp : row.entry.response = (Issue.choice row.sel row.entry).result :=
      a.job.settled.post.result
    exact ⟨c, by rw [resp, c]; rfl⟩
  · intro run
    simp [price, run] at fuel
    have c : Issue.choice row.sel row.entry = .run job.q := by
      rw [pick, Admission.decideRow, ite_eq_right valid,
        ite_eq_right (by simp [run]), ite_eq_right (Nat.not_lt.mpr fuel)]
    exact ⟨c, a.job.guest job.q c⟩

#print axioms decision
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
