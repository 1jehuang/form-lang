import FormLang.Architecture.ServicePlatformInstallStep

namespace FormLang.Architecture.ServicePlatformInstallHeader
open ServicePlatformInstallStep

theorem header {s : State} (txt : Text s.ram) (pc : s.pc = 0x10007d) :
    Path s {s with pc := 0x10008c, di := 0x102000, si := 0x100d14, cx := 32} 3 := by
  cases s
  simp only at pc txt
  subst_vars
  refine .step (op := .mov 7 0x102000) (len := 5) ?_ ?_
  · simp only [fetch, ite_eq_left (by decide : 0x10007d ≤ 0x10007d ∧ 0x10007d < 0x1000c9), txt.setup]
    have h := (ServicePlatformInstallDecode.setup []).1
    rw [List.append_nil] at h
    exact h
  refine .step (op := .mov 6 0x100d14) (len := 5) ?_ ?_
  · simp only [act, fetch, ite_eq_left (by decide : 0x10007d ≤ 0x100082 ∧ 0x100082 < 0x1000c9), txt.setup]
    have h := (ServicePlatformInstallDecode.setup []).2.1
    rw [List.append_nil] at h
    exact h
  refine .step (op := .mov 1 32) (len := 5) ?_ (.refl _)
  simp only [act, fetch, ite_eq_left (by decide : 0x10007d ≤ 0x100087 ∧ 0x100087 < 0x1000c9), txt.setup]
  have h := (ServicePlatformInstallDecode.setup []).2.2.1
  rw [List.append_nil] at h
  exact h

theorem lidt {s : State} (txt : Text s.ram) (pc : s.pc = 0x1000c1) :
    Path s {s with pc := 0x1000c9, idtr := ServiceLoader.block s.ram 0x1010ae 10} 1 := by
  cases s
  simp only at pc txt
  subst_vars
  refine .step (op := .lidt 0x1010ae) (len := 8) ?_ (.refl _)
  simp only [fetch, ite_eq_left (by decide : 0x10007d ≤ 0x1000c1 ∧ 0x1000c1 < 0x1000c9), txt.setup]
  have h := (ServicePlatformInstallDecode.setup []).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [List.append_nil] at h
  exact h

theorem loop {s : State} (txt : Text s.ram) (pc : s.pc = 0x100097) (pos : 0 < s.cx) :
    Path s {s with pc := if s.cx = 1 then 0x100099 else 0x10008c, cx := s.cx-1} 1 := by
  refine .step (op := .loop 13) (len := 2) ?_ ?_
  · rw [pc, fetch, ite_eq_left (by decide), txt.setup]
    have h := (ServicePlatformInstallDecode.setup []).2.2.2.2.2.2.1
    rw [List.append_nil] at h
    exact h
  have last : s.cx - 1 = 0 ↔ s.cx = 1 := by omega
  simp only [act, pc, ite_eq_right (Nat.ne_of_gt pos), last]
  exact .refl _

#print axioms header
#print axioms lidt
#print axioms loop
end FormLang.Architecture.ServicePlatformInstallHeader
