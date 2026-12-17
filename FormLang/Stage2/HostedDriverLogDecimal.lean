import FormLang.Stage2.HostedDriverLogCore

/-! Lines 299–330, including the three loops that format the byte count.
Scale pushes powers of ten in ascending order. Decimal pops one power per
column. Digit can subtract that power at most nine times. This also proves
that the words actually printed from the temporary buffer are all bytes. -/
namespace FormLang.Stage2.HostedDriver.Reporting

private structure Powers (s : St) (k : Nat) : Prop where
  top : s.regs R.q = 3030 + k
  table : ∀ i, i < k → s.mem (3030 + i) = 10^i

private structure Scale (s : St) (k : Nat) : Prop extends Powers s k where
  width : s.regs R.width = 10^k
  cap : s.regs R.n ≤ 8388608

/-- `k` columns remain. Reserving one space after the digits keeps the
entire packet in words 3010 through 3019, disjoint from the power table. -/
private structure Decimal (s : St) (k : Nat) : Prop extends Powers s k where
  lo : 3012 ≤ s.regs R.p
  room : s.regs R.p + k ≤ 3019
  bytes : ∀ i, 3010 ≤ i → i < s.regs R.p → s.mem i < 256
  left : s.regs R.n < 10^k

variable {s : St} {k : Nat}

private def pushed (s : St) : St :=
  let d := s.regs R.width + s.regs R.width
  let t := store s (s.regs R.q) (s.regs R.width)
  let u := setReg (setReg t R.q (s.regs R.q + 1)) R.id d
  setReg u R.width (d + d + d + d + d)

private def scaleTest := B.scale.drop 4

private theorem push_run (h : Scale s k) (room : k ≤ 6) :
    Run B.scale s scaleTest (pushed s) [] := by
  have q := h.top
  have w : s.regs R.width ≤ 10^6 := h.width ▸ Nat.pow_le_pow_right (by decide) room
  let d := s.regs R.width + s.regs R.width
  have small : d < 2^64 := by unfold d; omega
  have two : d + d < 2^64 := by unfold d; omega
  have three : d + d + d < 2^64 := by unfold d; omega
  have four : d + d + d + d < 2^64 := by unfold d; omega
  have five : d + d + d + d + d < 2^64 := by unfold d; omega
  refine Run.store (show s.regs R.q ≠ 9999 by omega) trivial trivial
    (show s.regs R.q < 33554432 by omega) ?_
  refine Run.assign ⟨trivial, trivial, show s.regs R.q + 1 < 2^64 by omega⟩ ?_
  refine Run.assign ⟨trivial, trivial, small⟩ ?_
  exact Run.assign ⟨⟨⟨⟨trivial, trivial, two⟩, trivial, three⟩, trivial, four⟩, trivial, five⟩ Run.refl

private theorem push_scale (h : Scale s k) : Scale (pushed s) (k+1) := by
  refine ⟨⟨?_, ?_⟩, ?_, h.cap⟩
  · change s.regs R.q + 1 = _
    rw [h.top, Nat.add_assoc]
  · intro i hi
    change Isa.upd s.mem (s.regs R.q) (s.regs R.width) (3030+i) = _
    rw [Isa.upd, h.top]
    split
    · have : i = k := by omega
      rw [this, h.width]
    · exact h.table _ (by omega)
  · let w := s.regs R.width
    change (w+w) + (w+w) + (w+w) + (w+w) + (w+w) = _
    rw [Nat.pow_succ, ← h.width]
    unfold w
    omega

private def padded (s : St) :=
  setReg (store (store (setReg s R.p 3010) 3010 32) 3011 40) R.p 3012

private theorem stop_scale (h : Scale s (k+1)) (room : k ≤ 6)
    (stop : ¬s.regs R.width ≤ s.regs R.n) :
    Run scaleTest s B.decimal (padded s) [] ∧ LogFrame s.mem (padded s).mem ∧
      Decimal (padded s) (k+1) := by
  refine ⟨?_, ?_, ⟨⟨h.top, ?_⟩, Nat.le_refl _, ?_, ?_, ?_⟩⟩
  · refine Run.no (decide_eq_false stop) trivial trivial (Run.assign trivial ?_)
    refine Run.store (show 3010 ≠ 9999 by decide) trivial trivial (show 3010 < 33554432 by decide) ?_
    refine Run.store (show 3011 ≠ 9999 by decide) ⟨trivial, trivial, show 3011 < 2^64 by decide⟩
      trivial (show 3011 < 33554432 by decide) ?_
    exact Run.assign ⟨trivial, trivial, show 3012 < 2^64 by decide⟩ (Run.label Run.refl)
  · exact (LogFrame.store 32 (a := 3010) (by unfold LogStable; decide)).trans
      (LogFrame.store 40 (by unfold LogStable; decide))
  · intro i hi
    change Isa.upd (Isa.upd s.mem 3010 32) 3011 40 (3030 + i) = _
    rw [Isa.upd, ite_eq_right (by omega), Isa.upd, ite_eq_right (by omega)]
    exact h.table i hi
  · change 3012 + (k+1) ≤ 3019
    omega
  · intro i lo hi
    change i < 3012 at hi
    rcases (show i = 3010 ∨ i = 3011 by omega) with rfl | rfl <;> exact of_decide_eq_true rfl
  · rw [h.width] at stop
    exact Nat.lt_of_not_ge stop

private theorem scale {s : St} {k : Nat} (h : Scale s k) (room : k ≤ 6) :
    ∃ t j, Run B.scale s B.decimal t [] ∧ LogFrame s.mem t.mem ∧
      t.regs R.kind = s.regs R.kind ∧ Decimal t (j+1) := by
  have run := push_run h room
  have next := push_scale h
  have frame : LogFrame s.mem (pushed s).mem :=
    LogFrame.store _ (by have := h.top; unfold LogStable; omega)
  by_cases again : (pushed s).regs R.width ≤ (pushed s).regs R.n
  · have more : k < 6 := by
      apply Nat.lt_of_not_ge
      intro hit
      have cap := next.cap
      rw [next.width, show k = 6 by omega] at again
      omega
    obtain ⟨t, j, tail, rest, kind, endState⟩ := scale next more
    have jump : Run scaleTest (pushed s) B.decimal t [] :=
      Run.yes (l := .scale) (decide_eq_true again) trivial trivial tail
    exact ⟨t, j, run.thenSilent jump, frame.trans rest, kind, endState⟩
  · obtain ⟨tail, rest, endState⟩ := stop_scale next room again
    exact ⟨_, k, run.thenSilent tail, frame.trans rest, rfl, endState⟩
termination_by 6 - k
decreasing_by omega

private structure Found (s t : St) : Prop where
  mem : t.mem = s.mem
  kind : t.regs R.kind = s.regs R.kind
  p : t.regs R.p = s.regs R.p
  q : t.regs R.q = s.regs R.q
  digit : 48 ≤ t.regs R.ch ∧ t.regs R.ch ≤ 57
  rem : t.regs R.n < s.regs R.width

private def subtracted (s : St) :=
  setReg (setReg s R.ch (s.regs R.ch + 1)) R.n (s.regs R.n - s.regs R.width)

private theorem digit (fuel : Nat) (lo : 48 ≤ s.regs R.ch) (hi : s.regs R.ch + fuel = 57)
    (left : s.regs R.n < (fuel+1) * s.regs R.width) :
    ∃ t, Run B.digit s B.emit t [] ∧ Found s t := by
  induction fuel generalizing s with
  | zero =>
    rw [Nat.one_mul] at left
    exact ⟨s, Run.yes (l := .emit) (decide_eq_true left) trivial trivial Run.refl,
      rfl, rfl, rfl, rfl, ⟨lo, by omega⟩, left⟩
  | succ fuel ih =>
    by_cases done : s.regs R.n < s.regs R.width
    · exact ⟨s, Run.yes (l := .emit) (decide_eq_true done) trivial trivial Run.refl,
        rfl, rfl, rfl, rfl, ⟨lo, by omega⟩, done⟩
    rw [Nat.succ_mul] at left
    have sub : s.regs R.n - s.regs R.width < (fuel+1) * s.regs R.width := by omega
    obtain ⟨t, tail, result⟩ := ih (s := subtracted s)
      (show 48 ≤ s.regs R.ch + 1 by omega) (show s.regs R.ch + 1 + fuel = 57 by omega) sub
    refine ⟨t, ?_, result.mem, result.kind, result.p, result.q, result.digit, result.rem⟩
    refine Run.no (decide_eq_false done) trivial trivial ?_
    exact Run.assign ⟨trivial, trivial, show s.regs R.ch + 1 < 2^64 by omega⟩
      (Run.assign ⟨trivial, trivial⟩ (Run.jump (l := .digit) tail))

private def popped (s : St) :=
  let q := s.regs R.q - 1
  setReg (setReg (setReg s R.q q) R.width (s.mem q)) R.ch 48

private theorem pop (h : Decimal s (k+1)) :
    ∃ t, Run B.decimal s B.emit t [] ∧ t.mem = s.mem ∧ t.regs R.kind = s.regs R.kind ∧
      Decimal t k ∧ t.regs R.p + k < 3019 ∧ t.regs R.ch ≤ 57 := by
  have q : s.regs R.q - 1 = 3030 + k := by have := h.top; omega
  have read : s.regs R.q - 1 < 33554432 := by have := h.room; omega
  have prep : Run B.decimal s B.digit (popped s) [] :=
    Run.assign ⟨trivial, trivial⟩ (Run.assign ⟨trivial, read⟩ (Run.assign trivial (Run.label Run.refl)))
  have width : (popped s).regs R.width = 10^k := by
    change s.mem (s.regs R.q - 1) = _
    rw [q, h.table k (Nat.lt_succ_self _)]
  have left : (popped s).regs R.n < (9+1) * (popped s).regs R.width := by
    rw [width, Nat.mul_comm, ← Nat.pow_succ]
    exact h.left
  obtain ⟨t, tail, found⟩ := digit 9 (show 48 ≤ 48 by decide) rfl left
  have mem : t.mem = s.mem := found.mem
  have ptr : t.regs R.p = s.regs R.p := found.p
  have room : t.regs R.p + k < 3019 := by have := h.room; omega
  refine ⟨t, prep.thenSilent tail, mem, found.kind,
    ⟨⟨found.q.trans q, ?_⟩, ptr.symm ▸ h.lo, Nat.le_of_lt room, ?_, ?_⟩, room, found.digit.2⟩
  · intro i hi
    rw [mem, h.table i (by omega)]
  · rw [ptr, mem]
    exact h.bytes
  · rw [← width]
    exact found.rem

private def advanced (s : St) :=
  setReg (store s (s.regs R.p) (s.regs R.ch)) R.p (s.regs R.p + 1)

private def moreDigits := B.emit.drop 2

private theorem column (h : Decimal s (k+1)) :
    ∃ u, Run B.decimal s moreDigits u [] ∧ LogFrame s.mem u.mem ∧
      u.regs R.kind = s.regs R.kind ∧ Decimal u k ∧ 3013 ≤ u.regs R.p := by
  obtain ⟨t, head, mem, kind, inv, room, byte⟩ := pop h
  have lo := inv.lo
  have emit : Run B.emit t moreDigits (advanced t) [] :=
    Run.store (show t.regs R.p ≠ 9999 by omega) trivial trivial (show t.regs R.p < 33554432 by omega)
      (Run.assign ⟨trivial, trivial, show t.regs R.p + 1 < 2^64 by omega⟩ Run.refl)
  have frame : LogFrame s.mem t.mem := by rw [mem]; exact .refl _
  refine ⟨_, head.thenSilent emit, frame.trans (LogFrame.store _ (by unfold LogStable; omega)),
    kind, ⟨⟨inv.top, ?_⟩, Nat.le_succ_of_le lo, ?_, ?_, inv.left⟩, Nat.succ_le_succ lo⟩
  · intro i hi
    change Isa.upd t.mem (t.regs R.p) (t.regs R.ch) (3030 + i) = _
    rw [Isa.upd, ite_eq_right (by omega), inv.table i hi]
  · change t.regs R.p + 1 + k ≤ 3019
    omega
  · intro i low high
    change i < t.regs R.p + 1 at high
    change Isa.upd t.mem (t.regs R.p) (t.regs R.ch) i < 256
    rw [Isa.upd]
    split
    · omega
    · exact inv.bytes i low (by omega)

private theorem columns (h : Decimal s (k+1)) :
    ∃ u, Run B.decimal s moreDigits u [] ∧ LogFrame s.mem u.mem ∧
      u.regs R.kind = s.regs R.kind ∧ Decimal u 0 ∧ 3013 ≤ u.regs R.p := by
  induction k generalizing s with
  | zero => exact column h
  | succ k ih =>
    obtain ⟨t, head, mem, kind, inv, _⟩ := column h
    obtain ⟨u, rest, frame, same, done⟩ := ih inv
    have more : t.regs R.q > 3030 := by have := inv.top; omega
    have tail : Run moreDigits t moreDigits u [] :=
      Run.yes (l := .decimal) (decide_eq_true more) trivial trivial rest
    exact ⟨u, head.thenSilent tail, mem.trans frame, same.trans kind, done⟩

/-- Word bounds for the newly written packet ` (digits `, including both
delimiters and the trailing space. No condition on old buffer data. -/
structure DecimalPacket (e : Event) : Prop where
  addr : e.before 9996 = 3010
  lo : 4 ≤ e.before 9997
  hi : e.before 9997 ≤ 10
  bytes : ∀ i, i < e.before 9997 → e.before (3010 + i) < 256

private def packet (s : St) : St :=
  args (store s (s.regs R.p) 32) 3010 (s.regs R.p - 3010 + 1)

private theorem close (h : Decimal s 0) (lo : 3013 ≤ s.regs R.p) :
    Run moreDigits s B.before_330 (packet s) [] ∧ LogFrame s.mem (packet s).mem ∧
      DecimalPacket (event (packet s) 2) := by
  have hi := h.room
  have stop : ¬s.regs R.q > 3030 := by have := h.top; omega
  refine ⟨?_, ?_, rfl, show 4 ≤ s.regs R.p - 3010 + 1 by omega,
    show s.regs R.p - 3010 + 1 ≤ 10 by omega, ?_⟩
  · refine Run.no (decide_eq_false stop) trivial trivial ?_
    refine Run.store (show s.regs R.p ≠ 9999 by omega) trivial trivial
      (show s.regs R.p < 33554432 by omega) (Run.slot ?_)
    exact Run.slot (safe := ⟨⟨trivial, trivial⟩, trivial, show s.regs R.p - 3010 + 1 < 2^64 by omega⟩)
      Run.refl
  · have frame : LogFrame s.mem (store s (s.regs R.p) 32).mem :=
      LogFrame.store _ (by unfold LogStable; omega)
    exact frame.trans (args_frame _ _ _)
  · intro i hit
    change i < s.regs R.p - 3010 + 1 at hit
    change Isa.upd (Isa.upd (Isa.upd (Isa.upd s.mem (s.regs R.p) 32) 9996 3010)
      9997 (s.regs R.p - 3010 + 1)) 9999 2 (3010 + i) < 256
    rw [Isa.upd, ite_eq_right (by omega), Isa.upd, ite_eq_right (by omega),
      Isa.upd, ite_eq_right (by omega), Isa.upd]
    split
    · decide
    · exact h.bytes _ (by omega) (by omega)

theorem size (s : St) (mode : s.regs R.mode = 3) (cap : s.mem 73 ≤ 8388608) :
    ∃ t e, Trace 2 B.after_298 s B.after_330 t [e] ∧ t.regs R.kind = s.regs R.kind ∧
      DecimalPacket e := by
  let a := setReg (setReg (setReg s R.n (s.mem 73)) R.q 3030) R.width 1
  have not4 : s.regs R.mode ≠ 4 := by omega
  have prep : Run B.after_298 s B.scale a [] :=
    Run.no (decide_eq_false not4) trivial trivial
      (Run.assign ⟨trivial, show 73 < 33554432 by decide⟩
        (Run.assign trivial (Run.assign trivial (Run.label Run.refl))))
  have start : Scale a 0 := ⟨⟨rfl, fun _ hit => False.elim (Nat.not_lt_zero _ hit)⟩, rfl, cap⟩
  obtain ⟨b, k, head, f, kind, inv⟩ := scale start (by decide)
  obtain ⟨c, mid, g, same, done, pos⟩ := columns inv
  obtain ⟨tail, frame, ready⟩ := close done pos
  have run := ((prep.thenSilent head).thenSilent mid).thenSilent tail
  have call : Trace 2 B.before_330 (packet c) B.after_330 (store (packet c) 9999 2)
      [event (packet c) 2] := issue trivial rfl
  exact ⟨_, _, (Trace.silent run ((f.trans g).trans frame)).trans call, same.trans kind, ready⟩

end FormLang.Stage2.HostedDriver.Reporting
