import FormLang.Architecture.ServiceResidentGrantRate
import FormLang.Sys.KResidentReviewRows

/-! Renaming the principal of a projected history makes no authentication or physical claim. -/
namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

def frame (p : Nat) (f : Frame) : Frame := {f with owner := p}

private theorem decode {f : Frame} {q : Request} (h : f.decode = some q) (p : Nat) :
    (frame p f).decode = some {q with owner := p} := by
  obtain ⟨_, fits, packet⟩ := Sys.KService.Wire.decode_iff.mp h
  exact Sys.KService.Wire.decode_iff.mpr ⟨rfl, fits, packet⟩

def job (p : Nat) (j : Job) : Job :=
  ⟨j.a, frame p j.f, {j.q with owner := p}, decode j.decoded p, j.ready⟩

def record (p : Nat) : Record → Record
  | .reject f t => .reject (frame p f) t
  | .reopen db => .reopen db
  | .paid j t b => .paid (job p j) t b

theorem relabel {i a xs z} (tr : Rate.Trace i a xs z) (p : Nat) :
    Rate.Trace p a (xs.map (record p)) z := by
  induction tr with
  | nil => exact .nil _
  | cons head _ ih =>
    refine .cons ?_ ih
    cases head with
    | reopen _ matched => exact .reopen p matched
    | paid j ok issued => exact .paid (job p j) ok issued
    | @reject s f t no =>
      refine Rate.Step.reject (f := frame p f) (t := t) (Rate.rejected_iff.mpr ?_)
      refine (Rate.rejected_iff.mp no).imp_left ?_
      intro refused q ok ready
      exact refused {q with owner := f.owner} (decode ok f.owner) ready

theorem samples (p : Nat) (xs : List Record) :
    (xs.map (record p)).filterMap Record.sample = xs.filterMap Record.sample := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.filterMap_cons, record, Record.sample, ih]

theorem approvals (p : Nat) (xs : List Record) :
    (xs.map (record p)).filterMap granted = (xs.filterMap granted).map (job p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | reject | reopen => exact ih
    | paid j t b => cases b <;> simp [List.filterMap_cons, record, granted, ih]

#print axioms relabel
#print axioms samples
#print axioms approvals

end FormLang.Architecture.ServiceResident.Grant.Restart
