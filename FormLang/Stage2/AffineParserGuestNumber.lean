import FormLang.Stage2.AffineParserGuestRun
import FormLang.Stage1.Run

/-!
# The decimal loop of `bootstrap/affine_source.form`

The span is nonempty but its words need not be digits. A register suffix
past two bytes keeps scanning for syntax errors without updating `val`.
Literals instead test the full width and the quotient and remainder before
multiplying. The successful cuts precede the first store of the result.
These are `NamedControl` paths. Rejection specifies an unpublished length,
not an exact diagnostic code or the state of the scratch registers.
-/
namespace FormLang.Stage2.AffineParserGuest
open SelfHost SelfHost.Stage1 AffineSource

/-- All memory and every register outside the number loop's scratch set. -/
structure NumberSaved (s t : St) : Prop where
  mem : t.mem = s.mem
  words : t.regs R.words = s.regs R.words
  text : t.regs R.text = s.regs R.text
  count : t.regs R.count = s.regs R.count
  out : t.regs R.out = s.regs R.out
  first : t.regs R.first = s.regs R.first
  tok : t.regs R.tok = s.regs R.tok
  tail : t.regs R.tail = s.regs R.tail
  stop : t.regs R.stop = s.regs R.stop
  kind : t.regs R.kind = s.regs R.kind
  terms : t.regs R.terms = s.regs R.terms

variable {s t u : St} {c : Nat} {cs ds : Token}

private theorem NumberSaved.trans (a : NumberSaved s t) (b : NumberSaved t u) : NumberSaved s u :=
  ⟨b.mem.trans a.mem, b.words.trans a.words, b.text.trans a.text, b.count.trans a.count,
   b.out.trans a.out, b.first.trans a.first, b.tok.trans a.tok, b.tail.trans a.tail,
   b.stop.trans a.stop, b.kind.trans a.kind, b.terms.trans a.terms⟩

private def exitPC (kind : Nat) : Cursor :=
  if kind = 0 ∨ kind = 1 then B.emit else B.destinationValue

private def digitPC : Token → Cursor
  | [] => B.digitsDone
  | _ :: _ => B.digit

/-- The rejection side also rules out *every* successful interpretation. -/
private def Outcome (pc : Cursor) (s : St) (spec : Nat → Prop) : Prop :=
  (Rejected pc s ∧ ∀ n, ¬spec n) ∨
    ∃ t, Run pc s (exitPC (s.regs R.kind)) t ∧ NumberSaved s t ∧ spec (t.regs R.val)

private theorem Outcome.prepend {p q : Cursor} {spec rest : Nat → Prop}
    (path : Run p s q t) (keep : NumberSaved s t) (eq : ∀ n, spec n ↔ rest n)
    (tail : Outcome q t rest) : Outcome p s spec := by
  rcases tail with ⟨bad, impossible⟩ | ⟨u, run, saved, ok⟩
  · exact .inl ⟨path.reject bad, fun n h => impossible n ((eq n).mp h)⟩
  · rw [keep.kind] at run
    exact .inr ⟨u, path.trans run, keep.trans saved, (eq _).mpr ok⟩

/-- `start` is fixed throughout. Charging width to the address difference
counts leading zeroes and also bytes for which accumulation was skipped. -/
private def Remaining (s : St) (ds : Token) (n : Nat) : Prop :=
  s.regs R.stop ≤ s.regs R.start + (if s.regs R.kind = 0 then 20 else 2) ∧
  (∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57) ∧ ds.foldl decimalStep (s.regs R.val) = n ∧
  n < 2^64 ∧ (s.regs R.kind ≠ 0 → n < 27)

/-- Only the first two bytes of a register suffix can be accumulated.
Their starting values are respectively zero and at most nine. -/
private structure Ready (s : St) : Prop where
  start : s.regs R.start ≤ s.regs R.p
  fit : s.regs R.val < 2^64
  width : s.regs R.kind = 0 → s.regs R.p ≤ s.regs R.start + 20
  small : s.regs R.p < s.regs R.start + 2 →
    s.regs R.val ≤ 9 * (s.regs R.p - s.regs R.start)

private theorem fold_lower (ds : Token) (v : Nat) : v ≤ ds.foldl decimalStep v := by
  induction ds generalizing v with
  | nil => exact Nat.le_refl _
  | cons c cs ih => exact Nat.le_trans (by unfold decimalStep; omega) (ih (decimalStep v c))

/-- Exact branch split, including equality with the quotient of UINT64_MAX. -/
private theorem literal (s : St) :
    (Run B.literal s B.halt s ∧
      (s.regs R.start + 20 ≤ s.regs R.p ∨ ¬Room (s.regs R.val) (s.regs R.ch))) ∨
    (Run B.literal s B.accumulate s ∧ s.regs R.p < s.regs R.start + 20 ∧
      Room (s.regs R.val) (s.regs R.ch)) := by
  by_cases wide : s.regs R.start + 20 ≤ s.regs R.p
  · exact .inl ⟨.yes (decide_eq_true wide) .refl, .inl wide⟩
  by_cases lt : s.regs R.val < 1844674407370955161
  · exact .inr ⟨.no (decide_eq_false wide) (.yes (decide_eq_true lt) .refl),
      Nat.lt_of_not_le wide, .inl lt⟩
  by_cases gt : 1844674407370955161 < s.regs R.val
  · exact .inl ⟨.no (decide_eq_false wide) (.no (decide_eq_false lt)
      (.yes (decide_eq_true gt) .refl)), .inr (by unfold Room; omega)⟩
  by_cases last : 53 < s.regs R.ch
  · exact .inl ⟨.no (decide_eq_false wide) (.no (decide_eq_false lt) (.no (decide_eq_false gt)
      (.yes (decide_eq_true last) .refl))), .inr (by unfold Room; omega)⟩
  exact .inr ⟨.no (decide_eq_false wide) (.no (decide_eq_false lt) (.no (decide_eq_false gt)
    (.no (decide_eq_false last) (.label .refl)))), Nat.lt_of_not_le wide, .inr ⟨by omega, by omega⟩⟩

private def added (s : St) : St :=
  let twice := s.regs R.val + s.regs R.val
  let quad := twice + twice
  let d := s.regs R.ch - 48
  let t := setReg (setReg (setReg s R.twice twice) R.quad quad) R.ch d
  setReg t R.val (quad + quad + twice + d)

private theorem accumulate (s : St) : Run B.accumulate s B.next_digit (added s) :=
  .assign (.assign (.assign (.assign (.label .refl))))

private theorem added_val (s : St) :
    (added s).regs R.val = decimalStep (s.regs R.val) (s.regs R.ch) := by
  let twice := s.regs R.val + s.regs R.val
  let quad := twice + twice
  change quad + quad + twice + (s.regs R.ch - 48) = _
  unfold quad twice decimalStep
  omega

/-- One successful iteration up to, but not including, the cursor increment. -/
private structure Digit (s t : St) (c : Nat) : Prop extends NumberSaved s t where
  start : t.regs R.start = s.regs R.start
  p : t.regs R.p = s.regs R.p
  range : 48 ≤ c ∧ c ≤ 57
  fit : t.regs R.val < 2^64
  width : s.regs R.kind = 0 → s.regs R.p < s.regs R.start + 20
  value : t.regs R.val = decimalStep (s.regs R.val) c ∨
    (s.regs R.kind ≠ 0 ∧ s.regs R.start + 2 ≤ s.regs R.p)

private theorem consumed (lo : 48 ≤ c) (hi : c ≤ 57)
    (width : s.regs R.kind = 0 → s.regs R.p < s.regs R.start + 20)
    (room : Room (s.regs R.val) c) : Digit s (added (setReg s R.ch c)) c :=
  ⟨by constructor <;> rfl, rfl, rfl, ⟨lo,hi⟩,
    (accumulate_fits lo hi room).2.2.2.2, width, .inl (added_val _)⟩

private theorem digit (ready : Ready s) (zero : s.mem 524287 = 0)
    (read : s.mem (s.regs R.p) = c) (stop : s.regs R.stop = s.regs R.p + (c :: cs).length) :
    (Rejected B.digit s ∧ ∀ n, ¬Remaining s (c :: cs) n) ∨
    ∃ t, Run B.digit s B.next_digit t ∧ Digit s t c := by
  subst c
  let c := s.mem (s.regs R.p)
  let u := setReg s R.ch c
  by_cases low : c < 48
  · exact .inl ⟨⟨u, .assign (.yes (decide_eq_true low) .refl), zero⟩,
      fun _ ok => Nat.not_le_of_lt low (ok.2.1 c (.head _)).1⟩
  by_cases high : 57 < c
  · exact .inl ⟨⟨u, .assign (.no (decide_eq_false low) (.yes (decide_eq_true high) .refl)), zero⟩,
      fun _ ok => Nat.not_le_of_lt high (ok.2.1 c (.head _)).2⟩
  have lo := Nat.le_of_not_lt low
  have hi := Nat.le_of_not_lt high
  by_cases lit : s.regs R.kind = 0
  · have head : Run B.digit s B.literal u :=
      .assign (.no (decide_eq_false low) (.no (decide_eq_false high) (.yes (decide_eq_true lit) .refl)))
    rcases literal u with ⟨halt, bad⟩ | ⟨run, width, room⟩
    · refine .inl ⟨⟨u, head.trans halt, zero⟩, ?_⟩
      rintro n ⟨width, _, rfl, fit, _⟩
      rcases bad with wide | full
      · change s.regs R.start + 20 ≤ s.regs R.p at wide
        rw [ite_eq_left lit] at width
        rw [List.length_cons] at stop
        omega
      · exact full ((room_iff lo hi).mpr (Nat.lt_of_le_of_lt (fold_lower cs _) fit))
    · exact .inr ⟨_, (head.trans run).trans (accumulate u), consumed lo hi (fun _ => width) room⟩
  by_cases skip : s.regs R.start + 2 ≤ s.regs R.p
  · refine .inr ⟨u, .assign ?_, ⟨by constructor <;> rfl,
      rfl, rfl, ⟨lo,hi⟩, ready.fit, fun h => (lit h).elim, .inr ⟨lit, skip⟩⟩⟩
    exact .no (decide_eq_false low) (.no (decide_eq_false high) (.no (decide_eq_false lit)
      (.yes (decide_eq_true skip) .refl)))
  have head : Run B.digit s B.accumulate u := by
    refine .assign ?_
    exact .no (decide_eq_false low) (.no (decide_eq_false high) (.no (decide_eq_false lit)
      (.no (decide_eq_false skip) (.jump .refl))))
  have small := ready.small (Nat.lt_of_not_le skip)
  exact .inr ⟨_, head.trans (accumulate u), consumed lo hi (fun h => (lit h).elim) (.inl (by omega))⟩

private def increment (s : St) : St := setReg s R.p (s.regs R.p + 1)

private theorem Digit.ready (step : Digit s t c) (ready : Ready s) : Ready (increment t) := by
  have start := ready.start
  refine ⟨?_, step.fit, ?_, ?_⟩
  · change t.regs R.start ≤ t.regs R.p + 1
    rw [step.start, step.p]
    omega
  · change t.regs R.kind = 0 → t.regs R.p + 1 ≤ t.regs R.start + 20
    rw [step.kind, step.p, step.start]
    exact step.width
  · change t.regs R.p + 1 < t.regs R.start + 2 →
      t.regs R.val ≤ 9 * (t.regs R.p + 1 - t.regs R.start)
    rw [step.p, step.start]
    intro short
    have small := ready.small (by omega)
    have := step.range
    rcases step.value with value | skipped
    · unfold decimalStep at value
      omega
    · omega

private theorem Digit.remaining (step : Digit s t c)
    (stop : s.regs R.stop = s.regs R.p + (c :: cs).length) (n : Nat) :
    Remaining s (c :: cs) n ↔ Remaining (increment t) cs n := by
  change Remaining s (c :: cs) n ↔ Remaining t cs n
  simp only [Remaining, List.forall_mem_cons, List.foldl_cons, step.range, true_and,
    step.stop, step.start, step.kind]
  rcases step.value with value | ⟨reg, skip⟩
  · rw [value]
  · -- After the second register byte the width test already rules out
    -- every value. The unchanged accumulator need not represent this fold.
    rw [List.length_cons] at stop
    have wide : ¬s.regs R.stop ≤ s.regs R.start + 2 := by omega
    simp only [ite_eq_right reg, wide, false_and]

private theorem next_digit (stop : s.regs R.stop = s.regs R.p + 1 + cs.length) :
    Run B.next_digit s (digitPC cs) (increment s) := by
  cases cs with
  | nil =>
    have done : ¬s.regs R.p + 1 < s.regs R.stop := by simp [stop]
    exact .assign (.no (decide_eq_false done) .refl)
  | cons c cs =>
    have more : s.regs R.p + 1 < s.regs R.stop := by rw [List.length_cons] at stop; omega
    exact .assign (.yes (decide_eq_true more) .refl)

private theorem bad_register (zero : s.mem 524287 = 0) : Rejected B.bad_register s :=
  ⟨store s 524286 2, .store (.jump .refl), zero⟩

private theorem done (ready : Ready s) (zero : s.mem 524287 = 0) (stop : s.regs R.stop = s.regs R.p) :
    Outcome B.digitsDone s (Remaining s []) := by
  have saved : NumberSaved s s := by constructor <;> rfl
  by_cases lit : s.regs R.kind = 0
  · refine .inr ⟨s, ?_, saved, ?_, by simp, rfl, ready.fit, fun h => (h lit).elim⟩
    · rw [exitPC, ite_eq_left (Or.inl lit)]
      exact .yes (decide_eq_true lit) .refl
    · rw [stop, ite_eq_left lit]
      exact ready.width lit
  by_cases wide : s.regs R.start + 2 < s.regs R.stop
  · have path : Run B.digitsDone s B.bad_register s :=
      .no (decide_eq_false lit) (.yes (decide_eq_true wide) .refl)
    refine .inl ⟨path.reject (bad_register zero), fun _ ok => ?_⟩
    exact Nat.not_le_of_lt wide (by simpa only [ite_eq_right lit] using ok.1)
  by_cases large : 26 < s.regs R.val
  · have path : Run B.digitsDone s B.bad_register s :=
      .no (decide_eq_false lit) (.no (decide_eq_false wide) (.yes (decide_eq_true large) .refl))
    refine .inl ⟨path.reject (bad_register zero), ?_⟩
    rintro _ ⟨_, _, rfl, _, reg⟩
    exact Nat.not_lt_of_ge large (reg lit)
  refine .inr ⟨s, ?_, saved, ?_, by simp, rfl, ready.fit, fun _ => by omega⟩
  · refine .no (decide_eq_false lit) (.no (decide_eq_false wide) (.no (decide_eq_false large) ?_))
    by_cases input : s.regs R.kind = 1
    · rw [exitPC, ite_eq_left (Or.inr input)]
      exact .yes (decide_eq_true input) .refl
    · rw [exitPC, ite_eq_right (show ¬(s.regs R.kind = 0 ∨ s.regs R.kind = 1) by omega)]
      exact .no (decide_eq_false input) .refl
  · rw [ite_eq_right lit]
    exact Nat.le_of_not_lt wide

private theorem loop (ready : Ready s) (zero : s.mem 524287 = 0)
    (mem : At s.mem (s.regs R.p) ds) (stop : s.regs R.stop = s.regs R.p + ds.length) :
    Outcome (digitPC ds) s (Remaining s ds) := by
  induction ds generalizing s with
  | nil => exact done ready zero stop
  | cons c cs ih =>
    obtain ⟨read, tail⟩ := At_cons.mp mem
    rcases digit ready zero read stop with bad | ⟨t, head, step⟩
    · exact .inl bad
    have next : t.regs R.stop = t.regs R.p + 1 + cs.length := by
      rw [step.stop, step.p, stop, List.length_cons]
      omega
    have same : NumberSaved t (increment t) := by constructor <;> rfl
    have rest : At t.mem (t.regs R.p + 1) cs := by rw [step.mem, step.p]; exact tail
    exact Outcome.prepend (head.trans (next_digit next)) (step.toNumberSaved.trans same)
      (step.remaining stop) (ih (step.ready ready) (by rw [same.mem, step.mem]; exact zero) rest next)

private theorem number_loop (ne : ds ≠ []) (mem : At s.mem (s.regs R.p) ds)
    (stop : s.regs R.stop = s.regs R.p + ds.length) (zero : s.mem 524287 = 0) :
    Outcome B.number s (fun n => Number (if s.regs R.kind = 0 then 20 else 2) ds n ∧
      n < 2^64 ∧ (s.regs R.kind ≠ 0 → n < 27)) := by
  let t := setReg (setReg s R.start (s.regs R.p)) R.val 0
  have ready : Ready t := ⟨Nat.le_refl _, (by decide : 0 < 2^64), fun _ => Nat.le_add_right _ _,
    fun _ => Nat.zero_le _⟩
  have head : Run B.number s (digitPC ds) t := by
    cases ds with
    | nil => contradiction
    | cons => exact .assign (.assign (.label .refl))
  refine Outcome.prepend head (by constructor <;> rfl) ?_
    (loop ready zero mem stop)
  intro n
  unfold Remaining
  have width : t.regs R.stop ≤ t.regs R.start + (if t.regs R.kind = 0 then 20 else 2) ↔
      ds.length ≤ (if s.regs R.kind = 0 then 20 else 2) := by
    rw [show t.regs R.stop = s.regs R.p + ds.length from stop]
    exact Nat.add_le_add_iff_left
  rw [width]
  exact ⟨fun ⟨h, bound⟩ => ⟨h.count, h.digits, h.value, bound⟩,
    fun ⟨len, digits, val, bound⟩ => ⟨⟨ne, len, digits, val⟩, bound⟩⟩

/-- A literal succeeds exactly for a `Number 20` fitting one word. The
returned word denotes the unbounded decimal fold, not its low bits. -/
theorem run_number_lit (ne : ds ≠ []) (mem : At s.mem (s.regs R.p) ds)
    (stop : s.regs R.stop = s.regs R.p + ds.length) (kind : s.regs R.kind = 0)
    (zero : s.mem 524287 = 0) :
    (Rejected B.number s ∧ readLit ds = none) ∨
    ∃ v t, readLit ds = some v ∧ Run B.number s B.emit t ∧ NumberSaved s t ∧
      t.regs R.val = v.toNat := by
  have result := number_loop ne mem stop zero
  unfold Outcome at result
  rw [kind] at result
  rcases result with ⟨bad, impossible⟩ | ⟨t, run, saved, num, fit, _⟩
  · refine .inl ⟨bad, ?_⟩
    cases h : readLit ds with
    | none => rfl
    | some v => exact (impossible v.toNat ⟨(readLit_iff ..).mp h, v.isLt, fun ne => (ne rfl).elim⟩).elim
  · let v := BitVec.ofNat 64 (t.regs R.val)
    have value : v.toNat = t.regs R.val := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt fit)
    exact .inr ⟨v, t, (readLit_iff ..).mpr (by rw [value]; exact num), run, saved, value.symm⟩

private theorem register (ne : ds ≠ []) (mem : At s.mem (s.regs R.p) ds)
    (stop : s.regs R.stop = s.regs R.p + ds.length) (kind : s.regs R.kind ≠ 0)
    (zero : s.mem 524287 = 0) :
    (Rejected B.number s ∧ readReg ds = none) ∨
    ∃ r t, readReg ds = some r ∧ Run B.number s (exitPC (s.regs R.kind)) t ∧
      NumberSaved s t ∧ t.regs R.val = r.val := by
  have result := number_loop ne mem stop zero
  unfold Outcome at result
  simp only [ite_eq_right kind] at result
  rcases result with ⟨bad, impossible⟩ | ⟨t, run, saved, num, _, bound⟩
  · refine .inl ⟨bad, ?_⟩
    cases h : readReg ds with
    | none => rfl
    | some r => exact (impossible r.val ⟨(readReg_iff ..).mp h,
        Nat.lt_trans r.isLt (by decide), fun _ => r.isLt⟩).elim
  · exact .inr ⟨⟨_, bound kind⟩, t, (readReg_iff ..).mpr num, run, saved, rfl⟩

/-- For `in` the register index and kind are ready for the term store. -/
theorem run_number_input (ne : ds ≠ []) (mem : At s.mem (s.regs R.p) ds)
    (stop : s.regs R.stop = s.regs R.p + ds.length) (kind : s.regs R.kind = 1)
    (zero : s.mem 524287 = 0) :
    (Rejected B.number s ∧ readReg ds = none) ∨
    ∃ r t, readReg ds = some r ∧ Run B.number s B.emit t ∧ NumberSaved s t ∧
      t.regs R.val = r.val := by
  have result := register ne mem stop (by omega) zero
  rw [kind] at result
  exact result

/-- For `out` the same checked register reaches the cut before `[2097154]`. -/
theorem run_number_out (ne : ds ≠ []) (mem : At s.mem (s.regs R.p) ds)
    (stop : s.regs R.stop = s.regs R.p + ds.length) (kind : s.regs R.kind = 2)
    (zero : s.mem 524287 = 0) :
    (Rejected B.number s ∧ readReg ds = none) ∨
    ∃ r t, readReg ds = some r ∧ Run B.number s B.destinationValue t ∧ NumberSaved s t ∧
      t.regs R.val = r.val := by
  have result := register ne mem stop (by omega) zero
  rw [kind] at result
  exact result

end FormLang.Stage2.AffineParserGuest
