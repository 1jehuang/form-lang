import FormLang.Stage2.RegisterGuestTable

/-! Execute the decimal guard *before* the multiplication at every digit.
`count` stores the original pointer plus twenty, so leading zeroes count.
The threshold check covers the final admissible value 18446744073709551615
and rejects an overflowing last digit without writing a partial token. -/
namespace FormLang.Stage2.RegisterGuest
open SelfHost SelfHost.Stage1 NamedParse

namespace Number
variable {s : St} {c d stop used : Nat} {cs : Bytes}

private def init (s : St) := setReg (setReg s R.count (s.regs R.p+20)) R.val 0

private theorem enter (s : St) : Run B.numeral s B.digit (init s) :=
  Run.assign (Run.assign (Run.label Run.refl))

private theorem check (s : St) :
    if s.regs R.p < s.regs R.count ∧ fits (s.regs R.val) (s.regs R.ch) then
      Run B.digit s B.accumulate s else Run B.digit s B.halt s := by
  by_cases width : s.regs R.p < s.regs R.count
  · simp only [width,true_and,fits]
    by_cases low : s.regs R.val < 1844674407370955161
    · rw [ite_eq_left low,ite_eq_left rfl]
      exact Run.no (decide_eq_false (Nat.not_le.mpr width))
        (Run.yes (l := .accumulate) (decide_eq_true low) Run.refl)
    rw [ite_eq_right low]
    by_cases high : s.regs R.val > 1844674407370955161
    · rw [ite_eq_left high,ite_eq_right (by decide)]
      exact Run.no (decide_eq_false (Nat.not_le.mpr width)) (Run.no (decide_eq_false low)
        (Run.yes (l := .halt) (decide_eq_true high) Run.refl))
    simp only [ite_eq_right high,decide_eq_true_eq]
    split
    · rename_i last
      exact Run.no (decide_eq_false (Nat.not_le.mpr width)) (Run.no (decide_eq_false low)
        (Run.no (decide_eq_false high) (Run.no (decide_eq_false (Nat.not_lt.mpr last))
          (Run.label Run.refl))))
    · rename_i over
      exact Run.no (decide_eq_false (Nat.not_le.mpr width)) (Run.no (decide_eq_false low)
        (Run.no (decide_eq_false high) (Run.yes (l := .halt) (decide_eq_true (Nat.lt_of_not_ge over))
          Run.refl)))
  · rw [ite_eq_right (fun h => width h.1)]
    exact Run.yes (l := .halt) (decide_eq_true (Nat.le_of_not_lt width)) Run.refl

private def next (s : St) (d : Nat) : St :=
  let twice := s.regs R.val + s.regs R.val
  let t := setReg s R.twice twice
  let t := setReg t R.quad (twice + twice)
  let t := setReg t R.ch (s.regs R.ch - 48)
  let t := setReg t R.val (accumulate (s.regs R.val) (s.regs R.ch))
  setReg (setReg t R.p (s.regs R.p + 1)) R.ch d

private theorem add (h : s.mem (s.regs R.p+1) = d) :
    Run B.accumulate s (if digit d then B.digit else B.literal) (next s d) := by
  iterate 6 refine Run.assign ?_
  change Run _ (next s (s.mem (s.regs R.p+1))) _ _
  rw [h]
  unfold digit
  by_cases high : d > 57
  · rw [ite_eq_left high,ite_eq_right (by decide)]
    exact Run.no (decide_eq_false (show ¬d < 48 by omega))
      (Run.no (decide_eq_false (Nat.not_le.mpr high)) (Run.label Run.refl))
  simp only [ite_eq_right high,decide_eq_true_eq]
  split
  · rename_i low
    exact Run.no (decide_eq_false (Nat.not_lt.mpr low))
      (Run.yes (l := .digit) (decide_eq_true (Nat.le_of_not_lt high)) Run.refl)
  · rename_i low
    exact Run.yes (l := .literal) (decide_eq_true (Nat.lt_of_not_ge low)) Run.refl

private def Result (s : St) (n : Nat) : Option Nat → Prop
  | some v => ∃ t, Run B.digit s B.literal t ∧ NumberPost s t n v
  | none => ∃ t, Run B.digit s B.halt t ∧ t.mem = s.mem

private theorem guard (hd : Digit c) (ch : s.regs R.ch = c)
    (count : s.regs R.count + used = s.regs R.p + 20)
    (ok : Run B.digit s B.accumulate s →
      Result s (cs.length+1) (digits (used+1) (accumulate (s.regs R.val) c) cs)) :
    Result s (c :: cs).length (digits used (s.regs R.val) (c :: cs)) := by
  have path := check s
  have wide : s.regs R.p < s.regs R.count ↔ used < 20 := by omega
  simp only [ch,wide] at path
  simp only [digits,(digit_iff c).mpr hd,true_and]
  split at path
  · rename_i yes
    rw [ite_eq_left yes]; exact ok path
  · rename_i no
    rw [ite_eq_right no]; exact ⟨s,path,rfl⟩

private theorem prepend {n : Nat} {out : Option Nat} (run : Run B.digit s B.digit (next s d))
    (tail : Result (next s d) n out) : Result s (n+1) out := by
  cases out with
  | none =>
    obtain ⟨t,rest,same⟩ := tail
    exact ⟨t,run.trans rest,same⟩
  | some v =>
    obtain ⟨t,rest,post⟩ := tail
    refine ⟨t,run.trans rest,post.mem,post.cursor,post.heap,post.gap,post.start,?_,post.val⟩
    have p : t.regs R.p = s.regs R.p + 1 + n := post.p
    omega

private theorem loop (all : ∀ x ∈ c :: cs, Digit x) (endDigit : ¬Digit stop)
    (data : At s.mem (s.regs R.p + 1) (cs ++ [stop])) (ch : s.regs R.ch = c)
    (count : s.regs R.count + used = s.regs R.p + 20) :
    Result s (c :: cs).length (digits used (s.regs R.val) (c :: cs)) := by
  induction cs generalizing s c used with
  | nil =>
    refine guard (all _ (.head _)) ch count ?_
    intro run
    have step := add (s := s) (At_cons.mp data).1
    rw [ite_eq_right (mt (digit_iff _).mp endDigit)] at step
    rw [digits]
    refine ⟨_,run.trans step,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [← ch]; rfl
  | cons d ds ih =>
    obtain ⟨hd,tl⟩ := List.forall_mem_cons.mp all
    refine guard hd ch count ?_
    intro run
    obtain ⟨read,rest⟩ := At_cons.mp data
    have step := add (s := s) read
    rw [ite_eq_left ((digit_iff d).mpr (tl _ (.head _)))] at step
    rw [← ch]
    refine prepend (run.trans step) (ih (s := next s d) (used := used+1) tl rest rfl ?_)
    change s.regs R.count + (used+1) = s.regs R.p + 1 + 20
    omega

theorem exact_run (all : ∀ x ∈ c :: cs, Digit x) (endDigit : ¬Digit stop)
    (data : At s.mem (s.regs R.p) ((c :: cs) ++ [stop])) (ch : s.regs R.ch = c) :
    match decimal (c :: cs) with
    | some v => ∃ t, Run B.numeral s B.literal t ∧ NumberPost s t (c :: cs).length v
    | none => ∃ t, Run B.numeral s B.halt t ∧ t.mem = s.mem := by
  have path := loop (s := init s) (used := 0) all endDigit (At_cons.mp data).2 ch rfl
  change Result (init s) (c :: cs).length (decimal (c :: cs)) at path
  cases h : decimal (c :: cs) with
  | none =>
    rw [h] at path
    obtain ⟨t,run,same⟩ := path
    exact ⟨t,(enter s).trans run,same⟩
  | some v =>
    rw [h] at path
    obtain ⟨t,run,post⟩ := path
    exact ⟨t,(enter s).trans run,post.mem,post.cursor,post.heap,post.gap,post.start,post.p,post.val⟩

end Number

theorem number : NumberCut := by
  intro s c stop v cs valid last data ch
  have path := Number.exact_run valid.2.2.1 last data ch
  rw [(decimal_iff _ _).mpr valid] at path
  exact path

theorem number_reject {s : St} {c stop : Nat} {cs : Bytes} (all : ∀ x ∈ c :: cs, Digit x)
    (last : ¬Digit stop) (data : At s.mem (s.regs R.p) ((c :: cs) ++ [stop]))
    (ch : s.regs R.ch = c) (bad : ¬∃ v, Decimal (c :: cs) v) :
    ∃ t, Run B.numeral s B.halt t ∧ t.mem = s.mem := by
  have path := Number.exact_run all last data ch
  rw [(decimal_reject _).mpr bad] at path
  exact path

end FormLang.Stage2.RegisterGuest
