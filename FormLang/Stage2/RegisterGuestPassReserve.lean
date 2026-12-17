import FormLang.Stage2.RegisterGuestPassSlot

/-!
# Reserving the fixed-width scalar image for a vector operation

`reserve` applies to VINIT, single-slot operations and transfers. A record
is written *before* the slot guard. On overflow, `reserve_over` describes
the actual surviving prefix, rather than promising rollback.
-/
namespace FormLang.Stage2.RegisterGuest
open SelfHost SelfHost.Stage1 Pass

structure Reservation (s t : St) (k : Nat) : Prop where
  pc : t.regs R.pc = s.regs R.pc + 4*k
  remaining : t.regs R.link = s.regs R.link - k
  cursor : t.regs R.cursor = s.regs R.cursor + 4
  regs : ∀ r, r ≠ R.pc → r ≠ R.link → r ≠ R.cursor → r ≠ R.gap → t.regs r = s.regs r
  record : At t.mem (s.regs R.cursor) [s.regs R.op, s.regs R.target, s.regs R.left, s.regs R.item]
  code : At t.mem (s.regs R.pc) (fences k)
  same : ∀ i, (i < s.regs R.cursor ∨ s.regs R.cursor + 4 ≤ i) →
    (i < s.regs R.pc ∨ s.regs R.pc + 4*k ≤ i) → t.mem i = s.mem i

structure Reserved (s t : St) : Prop extends Reservation s t (s.regs R.link) where
  gap : t.regs R.gap = if s.regs R.op = 16 then t.regs R.pc else s.regs R.gap

variable {s t : St} {k : Nat}

theorem Reserved.link (out : Reserved s t) : t.regs R.link = 0 := by rw [out.remaining, Nat.sub_self]

theorem Reservation.p (out : Reservation s t k) : t.regs R.p = s.regs R.p :=
  out.regs _ (by decide) (by decide) (by decide) (by decide)

theorem Reservation.count (out : Reservation s t k) : t.regs R.count = s.regs R.count :=
  out.regs _ (by decide) (by decide) (by decide) (by decide)

/-- Neither successful reservations nor partial reservations publish a
    result. No initial value of either status word is assumed here. -/
theorem Reservation.status (out : Reservation s t k) (code : s.regs R.pc + 4*k ≤ 524285)
    (records : 524287 < s.regs R.cursor) :
    t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 :=
  ⟨out.same _ (.inl (by omega)) (.inr code), out.same _ (.inl records) (.inr (by omega))⟩

private def recordState (s : St) :=
  let t := put4 s (s.regs R.cursor) (s.regs R.op) (s.regs R.target) (s.regs R.left) (s.regs R.item)
  setReg t R.cursor (s.regs R.cursor + 4)

private theorem record_run (line : s.mem (s.regs R.p) = 10) :
    Run B.reserve s B.slot (recordState s) := by
  refine Run.no (decide_eq_false (not_not_intro line)) ?_
  iterate 4 refine Run.store ?_
  exact Run.assign (Run.label Run.refl)

private theorem written (out : SlotPost (recordState s) t k)
    (away : s.regs R.pc + 4*k ≤ s.regs R.cursor) : Reservation s t k := by
  refine ⟨out.pc, out.link, out.regs _ (by decide) (by decide), ?_, ?_, out.code, ?_⟩
  · intro r p l c _
    rw [out.regs r p l]
    exact ite_eq_right c
  · refine At_frame (put4_at s _ _ _ _ _) ?_
    intro i lo _
    exact out.same i (.inr (Nat.le_trans away lo))
  · intro i record code
    exact (out.same i code).trans (put4_frame _ _ _ _ _ _ _ record)

private theorem set_gap (out : Reservation s t k) (v : Nat) : Reservation s (setReg t R.gap v) k := by
  refine ⟨out.pc, out.remaining, out.cursor, ?_, out.record, out.code, out.same⟩
  intro r p l c g
  exact (ite_eq_right g).trans (out.regs r p l c g)

/-- After the last slot, VINIT (and only VINIT) moves the start-of-body
    sentinel. A final store at 75532 is allowed; `next_line` checks again. -/
theorem reserve (line : s.mem (s.regs R.p) = 10) (positive : 0 < s.regs R.link)
    (room : s.regs R.pc + 4*(s.regs R.link-1) < 75536)
    (away : s.regs R.pc + 4*s.regs R.link ≤ s.regs R.cursor) :
    ∃ t, Run B.reserve s B.next_line t ∧ Reserved s t := by
  obtain ⟨t, run, slots⟩ := slot_full (s := recordState s) positive room
  have path := (record_run line).trans run
  have post := written slots away
  have op : t.regs R.op = s.regs R.op := slots.regs _ (by decide) (by decide)
  by_cases init : s.regs R.op = 16
  · have eq := op.trans init
    refine ⟨setReg t R.gap (t.regs R.pc), path.trans (Run.no (decide_eq_false (not_not_intro eq))
      (Run.assign (Run.jump (l := .next_line) Run.refl))), set_gap post _, ?_⟩
    rw [ite_eq_left init]; rfl
  · have ne : t.regs R.op ≠ 16 := by rw [op]; exact init
    refine ⟨t, path.trans (Run.yes (l := .next_line) (decide_eq_true ne) Run.refl), post, ?_⟩
    rw [ite_eq_right init]
    exact slots.regs _ (by decide) (by decide)

theorem reserve_bad (bad : s.mem (s.regs R.p) ≠ 10) : Run B.reserve s B.halt s :=
  Run.yes (l := .halt) (decide_eq_true bad) Run.refl

theorem reserve_over (line : s.mem (s.regs R.p) = 10) (positive : 0 < s.regs R.link)
    (over : 75536 ≤ s.regs R.pc + 4*(s.regs R.link-1))
    (away : s.regs R.pc + 4*s.regs R.link ≤ s.regs R.cursor) :
    ∃ k t, Run B.reserve s B.halt t ∧ Reservation s t k ∧ k < s.regs R.link ∧
      75536 ≤ t.regs R.pc ∧ t.regs R.gap = s.regs R.gap := by
  obtain ⟨k, t, run, out, short, full⟩ := slot_over (s := recordState s) positive over
  change k < s.regs R.link at short
  exact ⟨k, t, (record_run line).trans run, written out (by omega), short, full,
    out.regs _ (by decide) (by decide)⟩

end FormLang.Stage2.RegisterGuest
