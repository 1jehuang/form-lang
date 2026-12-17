import FormLang.Stage2.HostedFileStack

/-! Refine the `measure` cut (100 to 130) on a bounded byte count and an
admitted width. The data pointer may be arbitrary, and a valid address does
not imply a whole number of data words. All paths set the span diagnostic
before accessing the stack and are silent on the port. -/
namespace FormLang.Stage2.HostedFile.Measure
open HostPort
open HostPacking (Span Width)

def span (s : St) : Option Span := HostPacking.measure (s.regs R.data) (s.regs R.size) (s.regs R.width)

def target (s : St) : Cursor :=
  if (span s).isSome then if s.regs R.mode > 2 then B.narrow else B.read else B.halt

structure Post (s t : St) : Prop where
  regs : ∀ i, Fixed i → t.regs i = s.regs i
  frame : ∀ i, i ≠ 50007 → (i < 50020 ∨ 50044 ≤ i) → t.mem i = s.mem i
  error : t.mem 50007 = 3
  accepted : ∀ a, span s = some a → t.regs R.count = a.count ∧ t.regs R.last = a.last

theorem Post.measured {s t : St} (done : Post s t) {a : Span} (ok : span s = some a) : Measured t := by
  obtain ⟨c,l⟩ := done.accepted _ ok
  rw [Measured,done.regs R.data (.inl (by decide)),done.regs R.size (.inl (by decide)),
    done.regs R.width (.inl (by decide)),c,l]
  exact ok

private theorem branch (t : St) (low : t.regs R.data < 10000000) (count : t.regs R.count < 2^24) :
    Run B.measured t (if t.regs R.left = 0 ∧ t.regs R.data + t.regs R.count ≤ 10000000 then
      if t.regs R.mode > 2 then B.narrow else B.read else B.halt) t [] := by
  have sum : t.regs R.data + t.regs R.count < 2^64 := by omega
  by_cases rem : t.regs R.left = 0
  · refine .no (decide_eq_false (fun ne => ne rem)) ?_
    simp only [and_iff_right rem]
    split
    · rename_i fit
      refine .no' (decide_eq_false (Nat.not_lt.mpr fit)) ⟨⟨trivial,trivial,sum⟩,trivial⟩ ?_
      split
      · rename_i mode; exact .yes (decide_eq_true mode) .refl
      · rename_i mode; exact .no (decide_eq_false mode) .refl
    · rename_i large
      exact .yes' (decide_eq_true (Nat.lt_of_not_ge large)) ⟨⟨trivial,trivial,sum⟩,trivial⟩ .refl
  · rw [ite_eq_right (fun h => rem h.1)]
    exact .yes (decide_eq_true rem) .refl

private theorem reject (s : St) (bad : span s = none)
    (guard : Run B.measure s B.halt (store s 50007 3) []) :
    ∃ t, Run B.measure s (target s) t [] ∧ Post s t := by
  rw [target,bad]
  exact ⟨_,guard,fun _ _ => rfl,fun _ off _ => ite_eq_right off,rfl,by simp [bad]⟩

private theorem inside (s : St) (cap : s.regs R.size ≤ 8388608) (width : Width (s.regs R.width))
    (lo : 100000 ≤ s.regs R.data) (hi : s.regs R.data < 10000000) :
    ∃ t, Run B.measure s (target s) t [] ∧ Post s t := by
  let u := store s 50007 3
  have start : Run B.measure s B.stack u [] := .slot
    (.no (decide_eq_false (Nat.not_lt.mpr lo)) (.no (decide_eq_false (Nat.not_le.mpr hi)) .refl))
  obtain ⟨t,steps,endStack⟩ := stack u cap width
  have data : t.regs R.data = s.regs R.data := endStack.regs _ (.inl (by decide))
  have mode : t.regs R.mode = s.regs R.mode := endStack.regs _ (.inl (by decide))
  have result : HostPacking.divide (s.regs R.size) (s.regs R.width) = values t := endStack.result.symm
  have eq : span s = if t.regs R.left = 0 ∧ t.regs R.data + t.regs R.count ≤ 10000000 then
      some ⟨t.regs R.count,t.regs R.last⟩ else none := by
    rw [span,HostPacking.measure,ite_eq_left ⟨cap,width,lo,hi⟩,result,data]; rfl
  have finish : Run B.measured t (target s) t [] := by
    have path := branch t (data.symm ▸ hi) endStack.small
    rw [target,eq,←mode]
    split <;> rename_i test
    · rw [ite_eq_left test] at path; exact path
    · rw [ite_eq_right test] at path; exact path
  refine ⟨_,(start.thenSilent steps).thenSilent finish,endStack.regs,?_,?_,?_⟩
  · intro i off away
    exact (endStack.mem i away).trans (ite_eq_right off)
  · exact endStack.mem _ (.inl (by decide))
  · intro a h
    rw [eq] at h
    split at h
    · cases h; exact ⟨rfl,rfl⟩
    · contradiction

theorem run (s : St) (cap : s.regs R.size ≤ 8388608) (width : Width (s.regs R.width)) :
    ∃ t, Run B.measure s (target s) t [] ∧ Post s t := by
  by_cases lo : s.regs R.data < 100000
  · exact reject s (by rw [span,HostPacking.measure,ite_eq_right (by omega)])
      (.slot (.yes (decide_eq_true lo) .refl))
  by_cases hi : s.regs R.data ≥ 10000000
  · exact reject s (by rw [span,HostPacking.measure,ite_eq_right (by omega)])
      (.slot (.no (decide_eq_false lo) (.yes (decide_eq_true hi) .refl)))
  exact inside s cap width (Nat.le_of_not_lt lo) (Nat.lt_of_not_ge hi)

end FormLang.Stage2.HostedFile.Measure
