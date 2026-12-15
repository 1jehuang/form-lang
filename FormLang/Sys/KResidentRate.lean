import FormLang.Sys.KResidentRateHistory

/-!
# Rate-limited service histories and optimal free-call schedules

`Trace.realize` erases the bucket but preserves every settled grant, the
account endpoints and the effect of silently recovered debits. It constructs
one possible compiled service run, not a guarantee that calls complete.
Host-only refusals (including jobs rejected solely for rate) and reopens of
an unchanged account need no event in the erased run. `Trace.service_interval`
also applies to other realizations with interleaved peers and lost calls.

The sharpness witness concerns the mathematical integer bucket and u64
tickets, not storage range, host latency, availability or wall time.
-/
namespace FormLang.Sys.KResident.Rate
open KService
open KReservation (settled)
open KServiceRecovery (Action Event Job Nonrollback Run World attempt completed grants
  initial price put reply)

private theorem grants_cons (i : Nat) (e : Action) (es : List Event) :
    grants i ((i, e) :: es) = e.approval.toList ++ grants i es := by
  change (if i = i then e.approval.toList else []) ++ grants i es = _
  rw [ite_eq_left rfl]

private theorem completed_cons (i : Nat) (e : Action) (es : List Event) :
    completed i ((i, e) :: es) = e.completion.toList ++ completed i es := by
  change (if i = i then e.completion.toList else []) ++ completed i es = _
  rw [ite_eq_left rfl]

private def unissued (j : Job) : List Event :=
  let d : KReservation.State := ⟨j.after, j.a, j.after⟩
  [(j.f.owner, .prepare j), (j.f.owner, .commit), (j.f.owner, .restart d d), (j.f.owner, .recover)]

private theorem silent (j : Job) {w : World} (start : w j.f.owner = .idle (settled j.a)) :
    ∃ v, Run w (unissued j) v ∧ v j.f.owner = .idle (settled j.after) := by
  let d : KReservation.State := ⟨j.after, j.a, j.after⟩
  refine ⟨_, .cons start (.prepare j) (.cons (by simp [put]) (.commit j)
    (.cons (by simp [put]) (.restart _ (.committed j) d)
      (.cons (by simp [put]) (.recover _ (s := d) (.inr rfl)) (.nil _)))), ?_⟩
  simp [put, d]

/-- All issued jobs can complete with *no* delivered replies. In particular
neither the price ledger nor rate accounting depends on successful delivery. -/
theorem Trace.realize {i s xs t} (h : Trace i s xs t) {w : World}
    (start : w i = .idle (settled s.account)) :
    ∃ log u, Run w log u ∧ Nonrollback i log ∧ u i = .idle (settled t.account) ∧
      grants i log = xs.filterMap Record.approval ∧ completed i log = grants i log ∧
      log.filterMap reply = [] := by
  induction h generalizing w with
  | nil => exact ⟨[], w, .nil _, by simp [Nonrollback], start, rfl, rfl, rfl⟩
  | cons head _ ih =>
    cases head with
    | reject => exact ih start
    | reopen _ matched => cases matched.elim id id; exact ih start
    | paid j _ issued =>
      cases issued with
      | false =>
        obtain ⟨v, front, ready⟩ := silent j start
        obtain ⟨log, u, rest, keep, last, paid, done, lost⟩ := ih ready
        refine ⟨_, u, front.append rest, ?_, last, ?_, ?_, ?_⟩
        · simpa [Nonrollback, unissued, Action.Nonrollback] using keep
        · simpa [unissued, grants_cons, Action.approval, List.filterMap_cons, Record.approval] using paid
        · simpa [unissued, grants_cons, completed_cons, Action.approval, Action.completion] using done
        · exact lost
      | true =>
        obtain ⟨out, call⟩ := KTrace.Call.total j.a j.q
        have front := KServiceRecovery.granted j start call false
        obtain ⟨log, u, rest, keep, last, paid, done, lost⟩ :=
          ih (w := put w j.f.owner (.idle (settled j.after))) (by simp [put])
        refine ⟨_, u, front.append rest, ?_, last, ?_, ?_, ?_⟩
        · simpa [Nonrollback, attempt, Action.Nonrollback] using keep
        · simp [attempt, grants_cons, Action.approval, paid, Record.approval]
        · simp [attempt, grants_cons, completed_cons, Action.approval, Action.completion,
            (j.ledger call).2.1, done]
        · exact lost

/-- The existing reservation safety theorem applies to exactly these grants. -/
theorem Trace.project {i s xs t} (h : Trace i s xs t) :
    KReservation.History (settled s.account) ((xs.filterMap Record.approval).map KServiceRecovery.ticket)
      (settled t.account) := by
  obtain ⟨_, _, run, stable, last, paid, _⟩ := h.realize (w := initial fun _ => s.account) rfl
  have hist := run.project stable
  rw [last, paid] at hist
  exact hist

/-- For any corresponding segment of the crashable service, count grants
at reservation samples. A completion may instead use an earlier live grant,
so retain the pending job at both cuts. No assumption about delivery. -/
theorem Trace.service_interval {i s pre xs post t d w es u}
    (h : Trace i s (pre ++ xs ++ post) t) (clock : Within d (xs.filterMap Record.sample))
    (run : Run w es u) (paid : grants i es = xs.filterMap Record.approval) :
    (completed i es).length + (u i).pending.length ≤
      (w i).pending.length + (burst + d / period) := by
  obtain ⟨granted, tokens⟩ := h.interval clock
  have bound := (run.binding i).length_le
  rw [List.length_append, List.length_append, paid] at bound
  exact Nat.le_trans bound (Nat.add_le_add_left (Nat.le_trans granted tokens) _)

private theorem Debits.take {a ts b} (h : Debits a ts b) (n : Nat) :
    ∃ c, Debits a (ts.take n) c := by
  induction h generalizing n with
  | nil => exact ⟨_, by simp; exact .nil _⟩
  | cons paid _ ih =>
    cases n with
    | zero => exact ⟨_, .nil _⟩
    | succ n =>
      obtain ⟨_, rest⟩ := ih n
      exact ⟨_, .cons paid rest⟩

private def emptyJob (i epoch : Nat) (cancel : Bool) (room : epoch < 2^64 - 1) : Job :=
  let q : Request := ⟨i, epoch, 0, [], cancel⟩
  ⟨⟨epoch, 0⟩, KServiceSession.frame q, q,
    Wire.decode_encode q ⟨by change epoch < _; omega, by simp [q]⟩, rfl, room, by simp [price, q]⟩

private theorem free_schedule (i : Nat) (cancel : Bool) {a ts b} (h : Debits a ts b)
    (e : Nat) (room : ts.length ≤ 2^64 - 1 - e) :
    ∃ xs, Trace i ⟨⟨e, 0⟩, a⟩ xs ⟨⟨e + ts.length, 0⟩, b⟩ ∧
      xs.filterMap Record.sample = ts ∧ (xs.filterMap Record.approval).length = ts.length ∧
      ∀ p ∈ xs.filterMap Record.approval, p.1.cancel = cancel ∧ p.1.code = [] ∧ p.2 = 0 := by
  induction h generalizing e with
  | nil => exact ⟨[], .nil _, rfl, rfl, by simp⟩
  | @cons a t r ts b paid _ ih =>
    rw [List.length_cons] at room ⊢
    let j := emptyJob i e cancel (by omega)
    have zero : price j.q = 0 := by simp [price, j, emptyJob]
    have next : j.after = ⟨e + 1, 0⟩ := by simp [Job.after, KReservation.debit, j, emptyJob]
    have step := Step.paid j paid true
    rw [next] at step
    obtain ⟨xs, rest, times, count, free⟩ := ih (e + 1) (by omega)
    rw [show e + (ts.length + 1) = e + 1 + ts.length by omega]
    refine ⟨_, .cons step rest, ?_, ?_, ?_⟩
    · simp [Record.sample, times]
    · simp [Record.approval, count]
    · exact List.forall_mem_cons.mpr ⟨⟨rfl, rfl, zero⟩, free⟩

/-- `Trace.bound` is sharp for each owner, initial epoch and duration. Even
with zero fuel, either cancellations alone or empty programs alone attain
the limit. All samples are monotone and lie in the closed window `[0,d]`. -/
theorem sharp_free (i epoch d : Nat) (cancel : Bool) :
    ∃ xs b, Trace i ⟨⟨epoch, 0⟩, none⟩ xs ⟨⟨epoch + limit epoch d, 0⟩, b⟩ ∧
      Within d (xs.filterMap Record.sample) ∧ (xs.filterMap Record.sample).Pairwise (· ≤ ·) ∧
      (xs.filterMap Record.approval).length = limit epoch d ∧
      ∀ p ∈ xs.filterMap Record.approval, p.1.cancel = cancel ∧ p.1.code = [] ∧ p.2 = 0 := by
  obtain ⟨ts, _, debits, len, sorted, clock⟩ := sharp d
  obtain ⟨b, slice⟩ := debits.take (limit epoch d)
  have size : (ts.take (limit epoch d)).length = limit epoch d := by
    rw [List.length_take, len]
    exact Nat.min_eq_left (Nat.min_le_left ..)
  obtain ⟨xs, run, times, count, free⟩ := free_schedule i cancel slice epoch
    (by rw [size]; exact Nat.min_le_right ..)
  rw [size] at run count
  refine ⟨xs, b, run, ?_, ?_, count, free⟩
  · rw [times]
    apply Within.of_interval (lo := 0)
    intro x hx
    simpa using clock x (List.mem_of_mem_take hx)
  · rw [times]; exact sorted.take

end FormLang.Sys.KResident.Rate
