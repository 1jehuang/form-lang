import FormLang.Architecture.ServiceResidentFrontView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce

private theorem Site.cuts {d s} (p : Site d s) :
    (s.pc = 0x1003da → s.sp = 0x11b020 ∧ s.ax = 0) ∧
    (s.pc = 0x11e24f → 0 < s.rx ∧ s.ax.toUInt8 = d (s.rx-1)) := by
  cases p with
  | address h _ => simp [h]
  | poll q _ _ => cases q <;> simp_all
  | data q => cases q <;> simp_all
  | last q => cases q <;> simp_all

theorem Tracked.ret {x d s} (p : Tracked x d s) (pc : s.pc = 0x1003da) :
    s.sp = 0x11b020 ∧ s.ax = 0 := p.site.cuts.1 pc

theorem Reached.pending {x ie st d v} (p : Reached x ie st d v) :
    cursor v ≤ 8 ∧ (v.written = cursor v ∧ v.latch = none ∨
      v.written+1 = cursor v ∧ v.latch = some (d v.written)) := by
  cases p with
  | setup _ | serial _ _ | scrub _ _ => exact ⟨Nat.zero_le 8, .inl ⟨rfl,rfl⟩⟩
  | @intake _ s _ t =>
    refine ⟨t.bound, ?_⟩
    by_cases h : s.pc = 0x11e24f
    · obtain ⟨pos,al⟩ := t.site.cuts.2 h
      right
      simp only [State.written, committed, State.latch, cursor, ite_eq_left h]
      exact ⟨Nat.sub_add_cancel pos, congrArg some al⟩
    · left
      simp [State.written, committed, State.latch, cursor, h]
  | refusal _ t h _ =>
    refine ⟨t.bound, .inl ⟨?_,rfl⟩⟩
    simp [State.written, committed, cursor, h]

#print axioms Tracked.ret
#print axioms Reached.pending
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
