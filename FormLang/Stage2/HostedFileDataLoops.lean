import FormLang.Stage2.HostedFileRun

/-!
# Slot 20: both bounded word scans

One induction over the remaining iterations handles early exits and the
last successful iteration. At each source site the tests, pointer update,
branch back edge and dynamic address checks are proved separately. Neither
loop reads a port or changes memory.
-/
namespace FormLang.Stage2.HostedFile.Data
open HostPort

private theorem scan {n : Nat} {head pass fail : Cursor} {atIndex : Nat → St}
    {P : Nat → Prop} [DecidablePred P] {verdict : Bool}
    (nz : 0 < n) (spec : verdict = true ↔ ∀ i < n, P i)
    (step : ∀ i < n, Run head (atIndex i)
      (if P i then (if i+1 < n then head else pass) else fail)
      (if P i then atIndex (i+1) else atIndex i) []) :
    ∃ k, Run head (atIndex 0) (if verdict then pass else fail) (atIndex k) [] := by
  suffices go : ∀ d j, j+d = n → j < n → (∀ i < j, P i) →
      ∃ k, Run head (atIndex j) (if verdict then pass else fail) (atIndex k) [] from
    go n 0 (Nat.zero_add _) nz (by intro i hi; omega)
  intro d
  induction d with
  | zero => intro j hj lt; omega
  | succ d ih =>
    intro j hj lt prev
    have one := step j lt
    by_cases good : P j
    · rw [ite_eq_left good, ite_eq_left good] at one
      have next : ∀ i < j+1, P i := by
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact prev _ h
        · exact good
      by_cases more : j+1 < n
      · rw [ite_eq_left more] at one
        obtain ⟨k, tail⟩ := ih (j+1) (by omega) more next
        exact ⟨k, one.thenSilent tail⟩
      · rw [ite_eq_right more] at one
        rw [ite_eq_left (spec.mpr (fun i hi => next i (by omega)))]
        exact ⟨j+1, one⟩
    · rw [ite_eq_right good, ite_eq_right good] at one
      rw [ite_eq_right (fun hit => good (spec.mp hit j lt))]
      exact ⟨j, one⟩

private theorem overwrite (s : St) (i k : Nat) :
    setReg (setReg s R.p i) R.p k = setReg s R.p k := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.p <;> simp [setReg, h]

private def probe (s : St) (i : Nat) := setReg s R.p (s.regs R.data + i)

private theorem check_step (s : St) (bound : s.regs R.data + s.regs R.count ≤ 10000000)
    (i : Nat) (hi : i < s.regs R.count) :
    Run B.check_word (probe s i)
      (if s.mem (s.regs R.data+i) ≤ s.regs R.q then
        (if i+1 < s.regs R.count then B.check_word else B.pack_data) else B.halt)
      (if s.mem (s.regs R.data+i) ≤ s.regs R.q then probe s (i+1) else probe s i) [] := by
  have addr : s.regs R.data + i < 33554432 := by omega
  by_cases good : s.mem (s.regs R.data+i) ≤ s.regs R.q
  · rw [ite_eq_left good, ite_eq_left good]
    have inc : s.regs R.data + i + 1 < 2^64 := by omega
    have endp : s.regs R.data + s.regs R.count < 2^64 := by omega
    refine .no' (decide_eq_false (Nat.not_lt_of_ge good)) ⟨⟨trivial,addr⟩,trivial⟩
      (.assign' ⟨trivial,trivial,inc⟩ ?_)
    rw [show probe s (i+1) = setReg (probe s i) R.p (s.regs R.data+i+1) from (overwrite ..).symm]
    split
    · rename_i more
      have lt : s.regs R.data+i+1 < s.regs R.data + s.regs R.count := by omega
      exact .yes' (decide_eq_true lt) ⟨trivial,⟨trivial,trivial,endp⟩⟩ .refl
    · rename_i done
      have ge : ¬s.regs R.data+i+1 < s.regs R.data + s.regs R.count := by omega
      exact .no' (decide_eq_false ge) ⟨trivial,⟨trivial,trivial,endp⟩⟩ (.label .refl)
  · rw [ite_eq_right good, ite_eq_right good]
    exact .yes' (decide_eq_true (Nat.lt_of_not_ge good)) ⟨⟨trivial,addr⟩,trivial⟩ .refl

def fits (s : St) : Bool :=
  (List.range (s.regs R.count)).all fun i => decide (s.mem (s.regs R.data+i) ≤ s.regs R.q)

theorem fits_iff {s : St} : fits s = true ↔
    ∀ i < s.regs R.count, s.mem (s.regs R.data+i) ≤ s.regs R.q := by
  simp [fits, List.all_eq_true]

/-- Only entered for a positive count. The `width = 8` edge skips it. -/
theorem check_run (s : St) (nz : 0 < s.regs R.count)
    (bound : s.regs R.data + s.regs R.count ≤ 10000000) :
    ∃ k, Run B.check_data s (if fits s then B.pack_data else B.halt)
      (setReg s R.p (s.regs R.data+k)) [] := by
  obtain ⟨k, run⟩ := scan nz fits_iff (check_step s bound)
  exact ⟨k, .assign (.label run)⟩

private theorem compare_step (s : St) (bound : s.regs R.last < 2000000)
    (i : Nat) (hi : i < s.regs R.last+1) :
    Run B.compare (setReg s R.p i)
      (if s.mem (10000000+i) = s.mem (12000000+i) then
        (if i+1 < s.regs R.last+1 then B.compare else B.close_stage) else B.abort_stage)
      (if s.mem (10000000+i) = s.mem (12000000+i) then setReg s R.p (i+1) else setReg s R.p i) [] := by
  have l : 10000000+i < 33554432 := by omega
  have r : 12000000+i < 33554432 := by omega
  have a : 10000000+i < 2^64 := by omega
  have b : 12000000+i < 2^64 := by omega
  by_cases good : s.mem (10000000+i) = s.mem (12000000+i)
  · rw [ite_eq_left good, ite_eq_left good]
    have inc : i+1 < 2^64 := by omega
    refine .no' (decide_eq_false (not_not_intro good))
      ⟨⟨⟨trivial,trivial,a⟩,l⟩,⟨⟨trivial,trivial,b⟩,r⟩⟩ (.assign' ⟨trivial,trivial,inc⟩ ?_)
    rw [← overwrite s i (i+1)]
    split
    · rename_i more
      exact .yes (decide_eq_true (Nat.le_of_lt_succ more)) .refl
    · rename_i done
      exact .no (decide_eq_false (show ¬i+1 ≤ s.regs R.last by omega)) .refl
  · rw [ite_eq_right good, ite_eq_right good]
    exact .yes' (decide_eq_true good) ⟨⟨⟨trivial,trivial,a⟩,l⟩,⟨⟨trivial,trivial,b⟩,r⟩⟩ .refl

def agree (s : St) : Bool :=
  (List.range (s.regs R.last+1)).all fun i => s.mem (10000000+i) == s.mem (12000000+i)

theorem agree_iff {s : St} : agree s = true ↔
    ∀ i < s.regs R.last+1, s.mem (10000000+i) = s.mem (12000000+i) := by
  simp [agree, List.all_eq_true]

/-- Always inspect index zero. For an aligned length the last iteration
compares a whole, additional padding word. -/
theorem compare_run (s : St) (bound : s.regs R.last < 2000000) :
    ∃ k, Run B.compare (setReg s R.p 0) (if agree s then B.close_stage else B.abort_stage)
      (setReg s R.p k) [] :=
  scan (Nat.succ_pos _) agree_iff (compare_step s bound)

end FormLang.Stage2.HostedFile.Data
