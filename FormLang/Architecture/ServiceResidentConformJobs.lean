import FormLang.Architecture.ServiceResidentConformLedger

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

theorem job_at {a es js} {i : Nat} {e : Entry} (pair : Matched a es js) (hit : es[i]? = some e) :
    ∃ j : Job, js[i]? = some j ∧ e.frame = j.f ∧ e.post = j.after ∧
      e.charge = price j.q ∧ Sys.KServiceLedger.tickets e.response = 1 := by
  induction pair generalizing i with
  | nil => simp at hit
  | cons _ packet balance bill spent _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      subst e
      exact ⟨_, rfl, packet, balance, bill, spent⟩
    | succ i => exact ih (i := i) hit

private theorem owner_at {es : List Entry} {i : Nat} {e : Entry} (hit : es[i]? = some e) :
    (owned e.frame.owner es)[(owned e.frame.owner (es.take i)).length]? = some e := by
  unfold owned
  induction es generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at hit
      subst x
      simp
    | succ i =>
      have tail := ih (i := i) hit
      by_cases h : e.frame.owner = x.frame.owner <;>
        simp [h] at tail ⊢ <;> exact tail

theorem paid_at {a es records u} {i : Nat} {e : Entry} (p : Posting e.frame.owner a records u es)
    (hit : es[i]? = some e) :
    ∃ j : Job, (records.filterMap granted)[(owned e.frame.owner (es.take i)).length]? = some j ∧
      e.frame = j.f ∧ e.post = j.after ∧ e.charge = price j.q ∧
      Sys.KServiceLedger.tickets e.response = 1 := by
  obtain ⟨done, rest, eq, pair⟩ := p.jobs
  obtain ⟨j, atDone, facts⟩ := job_at pair (owner_at hit)
  refine ⟨j, ?_, facts⟩
  rw [eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atDone).choose, atDone]

#print axioms job_at
#print axioms paid_at
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
