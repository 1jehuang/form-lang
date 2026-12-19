import FormLang.Machine.ObjectFetch

namespace FormLang.Machine.ObjectEncoder
open FormLang.Backend.X64

/-- Well-formed instructions with an in-range displacement emit one to ten bytes. -/
theorem encodes {i : XInstr} {d : Int} (hi : XOk i) (hd : fits32 d = true) :
    ∃ bs, enc d i = .ok bs ∧ 0 < bs.length ∧ bs.length ≤ 10 := by
  cases i <;> simp only [XOk] at hi
  case' ldz | stn => rcases hi.1 with rfl | rfl | rfl
  all_goals
    simp only [enc, hd, ite_true, leaSib]
    try rw [ite_eq_right hi.2.2.2]
    refine ⟨_, rfl, ?_⟩
    simp only [memB, memW, rr, pushPop, leI, le, List.length_append,
      List.length_map, List.length_range, List.length_cons, List.length_nil]
    (repeat' split) <;> simp

end FormLang.Machine.ObjectEncoder
