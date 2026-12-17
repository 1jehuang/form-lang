import FormLang.Architecture.ServiceResidentInterruptTrack

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
variable {a h e : Mark}

theorem Line.refl (a : Mark) : Line a a := by
  refine ⟨Nat.le_refl _, ?_, rfl, rfl⟩
  rw [Nat.sub_self]
  exact .done

theorem Line.split (path : Line a e) (k : Nat) (lo : a.index ≤ k) (hi : k ≤ e.index) :
    ∃ h, Line a h ∧ h.index = k ∧ Line h e := by
  obtain ⟨pc, cpu, pre, rest⟩ := ServicePilotTickCuts.split path.live (k - a.index)
    (Nat.sub_le_sub_right hi _)
  rw [show e.index - a.index - (k - a.index) = e.index - k by omega] at rest
  exact ⟨⟨a.restore, pc, cpu, k, a.credit⟩, ⟨lo, pre, rfl, rfl⟩, rfl,
    ⟨hi, rest, path.restore, path.credit⟩⟩

theorem Line.join (x : Line a h) (y : Line h e) : Line a e := by
  refine ⟨Nat.le_trans x.order y.order, ?_, y.restore.trans x.restore, y.credit.trans x.credit⟩
  have lo := x.order
  have hi := y.order
  rw [show e.index - a.index = h.index - a.index + (e.index - h.index) by omega]
  exact ServicePilotTickSuffix.append x.live y.live

theorem Line.exec (x : Line a h) : drive (h.index - a.index) a.pc a.cpu = some (h.pc, h.cpu) :=
  drive_iff.mpr x.live

#print axioms Line.refl
#print axioms Line.split
#print axioms Line.join
#print axioms Line.exec

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
