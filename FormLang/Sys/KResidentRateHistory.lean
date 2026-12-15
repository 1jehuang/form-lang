import FormLang.Sys.KResidentRateBucket
import FormLang.Sys.KResidentReservationBatch

/-!
# Durable rate checks at the resident reservation boundary

One authenticated, serialized account, projected at settled boundaries.
As in `KReservation`, assume atomic publications and protected, authentic
anchor endpoints. Here a digest covers the *entire* `Snapshot` for that
fixed identity, including the presence or absence of the rate row. An
offline database that matches neither endpoint cannot rejoin the history.

`reserve` is the ordinary path through `service.py` and `ingress._reserve`
after framing. `Reservation.job` checks decoding, ticket, epoch room and
fuel before the clock is used. A sample on a preflight refusal is ignored.
The frame and job are the service model's, not a verification of Python,
JSON, storage, integer conversions, the host clock or I/O.
-/
namespace FormLang.Sys.KResident.Rate
open KService
open KServiceRecovery (Job Refuse price)
open KServiceSession (Frame)

structure Snapshot where
  account : Account
  bucket : Bucket

def reserve (s : Snapshot) (f : Frame) (now : Int) : Option Job × Snapshot :=
  match Reservation.job s.account f with
  | none => (none, s)
  | some j =>
    match charge? s.bucket now with
    | none => (none, s)
    | some r => (some j, ⟨j.after, some r⟩)

theorem rejected_iff {s f now} : (reserve s f now).1 = none ↔
    Refuse s.account f ∨ (refill s.bucket now).credit < period := by
  rw [← Reservation.job_none, ← refused_iff]
  cases job : Reservation.job s.account f <;> cases paid : charge? s.bucket now <;>
    simp [reserve, job, paid]

/-- Even accumulated fractional credit on a rejected attempt is not written. -/
theorem rejected_unchanged {s f now} (no : (reserve s f now).1 = none) :
    (reserve s f now).2 = s := by
  cases job : Reservation.job s.account f <;> cases paid : charge? s.bucket now <;>
    simp [reserve, job, paid] at no ⊢

theorem reserve_job (j : Job) (b : Bucket) (now : Int) :
    reserve ⟨j.a, b⟩ j.f now = match charge? b now with
      | none => (none, ⟨j.a, b⟩)
      | some r => (some j, ⟨j.after, some r⟩) := by
  rw [reserve, Reservation.job_self]

/-- Cancellation and an empty program are both free in fuel, not in rate
or epoch. This applies to every eligible decoded job, even at zero fuel. -/
theorem free_job (j : Job) (free : j.q.cancel = true ∨ j.q.code = [])
    (b : Bucket) (now : Int) :
    price j.q = 0 ∧ reserve ⟨j.a, b⟩ j.f now = match charge? b now with
      | none => (none, ⟨j.a, b⟩)
      | some r => (some j, ⟨⟨j.a.epoch + 1, j.a.fuel⟩, some r⟩) := by
  have zero : price j.q = 0 := by rcases free with h | h <;> simp [price, h]
  exact ⟨zero, by rw [reserve_job, Job.after, zero]; rfl⟩

def Recovers (old next db : Snapshot) := db = old ∨ db = next

/-- `issued = true` is the settled grant, not guest success or delivery.
`false` accounts for a silently recovered successor, using the *original*
reservation sample. Recovering the old endpoint instead is a reopen. -/
inductive Record where
  | reject (f : Frame) (now : Int)
  | reopen (db : Snapshot)
  | paid (j : Job) (now : Int) (issued : Bool)

def Record.sample : Record → Option Int
  | .paid _ t _ => some t
  | _ => none

def Record.approval : Record → Option (Request × Nat)
  | .paid j _ true => some (j.q, price j.q)
  | _ => none

inductive Step : Nat → Snapshot → Record → Snapshot → Prop where
  | reject {s f t} (no : (reserve s f t).1 = none) : Step f.owner s (.reject f t) s
  | reopen (i : Nat) {s db} (matched : Recovers s s db) : Step i s (.reopen db) db
  | paid {b t r} (j : Job) (ok : charge? b t = some r) (issued : Bool) :
      Step j.f.owner ⟨j.a, b⟩ (.paid j t issued) ⟨j.after, some r⟩

/-- Normal return has exactly the state and grant selected by `reserve`. -/
theorem submit (s : Snapshot) (f : Frame) (t : Int) :
    let out := reserve s f t
    Step f.owner s (match out.1 with | none => .reject f t | some j => .paid j t true) out.2 := by
  cases s with
  | mk a b =>
    cases job : Reservation.job a f with
    | none =>
      have no : reserve ⟨a,b⟩ f t = (none, ⟨a,b⟩) := by simp [reserve, job]
      simp only [no]
      exact .reject (by rw [no])
    | some j =>
      obtain ⟨rfl, rfl⟩ := Reservation.job_some job
      cases paid : charge? b t with
      | none =>
        simp only [reserve_job, paid]
        exact .reject (by rw [reserve_job, paid])
      | some r =>
        simp only [reserve_job, paid]
        exact .paid j paid true

/-- A settled reboot cannot trade a spent bucket for another even if the
epoch and fuel match. A mismatching database has no reopen step. -/
theorem Step.settled {i s db u} (h : Step i s (.reopen db) u) : db = s ∧ u = s := by
  cases h with
  | reopen _ matched => exact ⟨matched.elim id id, matched.elim id id⟩

/-- Before final publication either endpoint is legal but **neither**
authorizes execution. Taking the successor burns both the ticket and token. -/
theorem interrupted {b t r db} (j : Job) (paid : charge? b t = some r)
    (matched : Recovers ⟨j.a, b⟩ ⟨j.after, some r⟩ db) :
    Step j.f.owner ⟨j.a, b⟩ (.reopen db) db ∨
    Step j.f.owner ⟨j.a, b⟩ (.paid j t false) db := by
  rcases matched with rfl | rfl
  · exact .inl (.reopen _ (.inl rfl))
  · exact .inr (.paid j paid false)

inductive Trace (i : Nat) : Snapshot → List Record → Snapshot → Prop where
  | nil (s) : Trace i s [] s
  | cons {s x u xs t} (head : Step i s x u) (tail : Trace i u xs t) : Trace i s (x :: xs) t

theorem Trace.cut {i s xs ys t} (h : Trace i s (xs ++ ys) t) :
    ∃ u, Trace i s xs u ∧ Trace i u ys t := by
  induction xs generalizing s with
  | nil => exact ⟨_, .nil _, h⟩
  | cons x xs ih =>
    cases h with
    | cons step rest =>
      obtain ⟨_, left, right⟩ := ih rest
      exact ⟨_, .cons step left, right⟩

/-- Count every durable debit exactly once. Unobserved reservations may
explain extra epoch advances, never extra grants. Rejections cost neither. -/
theorem Trace.meter {i s xs t} (h : Trace i s xs t) :
    Debits s.bucket (xs.filterMap Record.sample) t.bucket ∧
    t.account.epoch = s.account.epoch + (xs.filterMap Record.sample).length ∧
    (xs.filterMap Record.approval).length ≤ (xs.filterMap Record.sample).length ∧
    (xs.filterMap Record.sample).length ≤ 2^64 - 1 - s.account.epoch := by
  induction h with
  | nil => exact ⟨.nil _, rfl, Nat.le_refl _, Nat.zero_le _⟩
  | cons step _ ih =>
    cases step with
    | reject => exact ih
    | reopen _ matched => cases matched.elim id id; exact ih
    | paid j paid issued =>
      obtain ⟨tail, epoch, count, room⟩ := ih
      refine ⟨.cons paid tail, ?_, ?_, ?_⟩
      · simp only [List.filterMap_cons, Record.sample, List.length_cons,
          Job.after, KReservation.debit] at epoch ⊢
        omega
      · cases issued <;> simp only [List.filterMap_cons, Record.approval, Record.sample,
          List.length_cons] <;> omega
      · have := j.ready.2.1
        simp only [List.filterMap_cons, Record.sample, List.length_cons,
          Job.after, KReservation.debit] at room ⊢
        omega

/-- Even a full bucket cannot exceed the number of remaining tickets. -/
def limit (epoch d : Nat) := min (burst + d / period) (2^64 - 1 - epoch)

theorem Trace.bound {i s xs t d} (h : Trace i s xs t) (clock : Within d (xs.filterMap Record.sample)) :
    (xs.filterMap Record.approval).length ≤ limit s.account.epoch d := by
  obtain ⟨paid, _, count, room⟩ := h.meter
  exact Nat.le_trans count (Nat.le_min.mpr ⟨paid.bound clock, room⟩)

/-- Any contiguous interval, with arbitrary earlier and later traffic.
The clock constraint concerns only this account's durable debit samples,
not refusal times, restart times, reply times or other accounts. -/
theorem Trace.interval {i s pre xs post t d} (h : Trace i s (pre ++ xs ++ post) t)
    (clock : Within d (xs.filterMap Record.sample)) :
    (xs.filterMap Record.approval).length ≤ (xs.filterMap Record.sample).length ∧
    (xs.filterMap Record.sample).length ≤ burst + d / period := by
  obtain ⟨_, front, _⟩ := h.cut
  obtain ⟨_, _, middle⟩ := front.cut
  obtain ⟨paid, _, count, _⟩ := middle.meter
  exact ⟨count, paid.bound clock⟩

/-- Reopens and refusals cannot restore spent tokens. Only elapsed credit
above the charged row's high-water mark is available. With `hi = r.updated`
an exhausted row cannot admit another job, even via restart. -/
theorem Trace.no_refund {i a r xs u hi} (h : Trace i ⟨a, some r⟩ xs u)
    (clock : ∀ t ∈ xs.filterMap Record.sample, t ≤ hi) :
    (xs.filterMap Record.approval).length * period + remaining hi u.bucket ≤
      r.credit + (hi - r.updated).toNat := by
  obtain ⟨paid, _, count, _⟩ := h.meter
  have used := paid.budget clock
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right period count) _) used

end FormLang.Sys.KResident.Rate
