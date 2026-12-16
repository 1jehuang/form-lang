import FormLang.Stage2.LogicInstanceGuestUniversals

/-! `table_entry`: copy the cache in order to the first unoccupied word.
The stop test precedes the capacity and zero tests, including when the
last word has been used or there are no proof indices. -/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

structure Emitted (s t : St) : Prop where
  pc : t.regs R.pc = s.regs R.pc
  q : t.regs R.q = s.regs R.q
  width : t.regs R.indices = s.regs R.indices
  out : t.regs R.out = s.regs R.out + (s.regs R.indices - s.regs R.n)
  room : t.regs R.out ≤ 1548866
  same : ∀ j, j < s.regs R.out + 524288 ∨ t.regs R.out + 524288 ≤ j → t.mem j = s.mem j
  entries : ∀ i, i < s.regs R.indices - s.regs R.n →
    t.mem (s.regs R.out + i + 524288) = s.mem (s.regs R.p + s.regs R.n + i)

variable {s t : St}

private def writeEntry (s : St) :=
  let u := store s (s.regs R.out+524288) (s.mem (s.regs R.p+s.regs R.n))
  setReg (setReg u R.out (s.regs R.out+1)) R.n (s.regs R.n+1)

private theorem write_other (j : Nat) (ne : j ≠ s.regs R.out+524288) :
    (writeEntry s).mem j = s.mem j := ite_eq_right ne

private theorem write_here (s : St) :
    (writeEntry s).mem (s.regs R.out+524288) = s.mem (s.regs R.p+s.regs R.n) := by
  simp [writeEntry,setReg,store]

private theorem entry_run (pending : Pending s) (ne : s.regs R.n ≠ s.regs R.indices)
    (pass : ¬Rejected B.table_entry s) :
    Run B.table_entry s B.table_entry (writeEntry s) ∧ s.regs R.out < 1548866 := by
  by_cases full : s.regs R.out ≥ 1548866
  · exact False.elim (pass (.stop pending
      (.no (decide_eq_false ne) (.yes (decide_eq_true full) .refl))))
  by_cases empty : s.mem (s.regs R.p+s.regs R.n) = 0
  · exact False.elim (pass (.stop pending (.no (decide_eq_false ne)
      (.no (decide_eq_false full) (.yes (decide_eq_true empty) .refl)))))
  exact ⟨.no (decide_eq_false ne) (.no (decide_eq_false full) (.no (decide_eq_false empty)
    (.store (.assign (.assign (.jump .refl)))))),by omega⟩

private theorem Emitted.prev (h : Emitted (writeEntry s) t)
    (lo : s.regs R.p + s.regs R.indices ≤ 260000) (lt : s.regs R.n < s.regs R.indices) :
    Emitted s t := by
  have start : (writeEntry s).regs R.out = s.regs R.out + 1 := rfl
  have width : (writeEntry s).regs R.indices = s.regs R.indices := rfl
  have n : (writeEntry s).regs R.n = s.regs R.n + 1 := rfl
  have ptr : (writeEntry s).regs R.p = s.regs R.p := rfl
  have count := h.out
  refine ⟨h.pc,h.q,h.width,by omega,h.room,?_,?_⟩
  · intro j outside
    exact (h.same j (by omega)).trans (ite_eq_right (by omega))
  · intro i bound
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [h.same _ (.inl (by omega)),write_here]
    | succ i =>
      have eq := h.entries i (by omega)
      rw [start,ptr,n,show s.regs R.out + 1 + i = s.regs R.out + i.succ by omega,
        show s.regs R.p + (s.regs R.n + 1) + i = s.regs R.p + s.regs R.n + i.succ by omega] at eq
      exact eq.trans (ite_eq_right (by omega))

theorem entries (pending : Pending s) (lo : s.regs R.p + s.regs R.indices ≤ 260000)
    (bound : s.regs R.n ≤ s.regs R.indices) (room : s.regs R.out ≤ 1548866)
    (pass : ¬Rejected B.table_entry s) : ∃ t, Run B.table_entry s B.next_table t ∧ Emitted s t := by
  generalize size : s.regs R.indices - s.regs R.n = n
  induction n generalizing s with
  | zero =>
    have eq : s.regs R.n = s.regs R.indices := by omega
    exact ⟨s,.yes (decide_eq_true eq) .refl,rfl,rfl,rfl,by omega,room,
      fun _ _ => rfl,fun i hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨path,space⟩ := entry_run pending (by omega) pass
    have keep : Pending (writeEntry s) :=
      ⟨(write_other _ (by omega)).trans pending.1,(write_other _ (by omega)).trans pending.2⟩
    have next : (writeEntry s).regs R.n = s.regs R.n + 1 := rfl
    have width : (writeEntry s).regs R.indices = s.regs R.indices := rfl
    obtain ⟨t,tail,done⟩ := ih keep lo (by omega) space (noReject pass path) (by omega)
    exact ⟨t,path.trans tail,done.prev lo (by omega)⟩

end FormLang.Stage2.LogicParserGuest.Instances
