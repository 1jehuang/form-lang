import FormLang.Architecture.ServicePlatformVoluntaryStep

namespace FormLang.Architecture.ServicePlatformVoluntaryRefuse
open Backend.X64 ServicePlatformVoluntaryStep
open ServicePlatformFrontStep (cmp)

/-- The first failed comparison skips `keep` and reaches the service TEST with RDX zero. -/
theorem invalid {m} {x : XSt} (txt : ServicePlatformYieldText.Text m)
    (zero : x.r 2 = 0)
    (bad : BootInterrupt.valid (x.m.mem (x.r RSP + 168) % 2^64)
      (x.m.mem (x.r RSP + 160) % 2^64) (x.m.mem (x.r RSP + 136) % 2^64) = false) :
    ∃ y n, n ≤ 10 ∧ Path m ⟨x, 0x1002b7, 0, []⟩ ⟨y, 0x1002fd, 0, []⟩ n ∧ y.r 2 = 0 := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, _⟩ := ServicePlatformVoluntaryDecode.sites txt
  let w := fun k => x.m.mem (x.r RSP + k)
  let ss := w 168 % 2^64
  let sp := w 160 % 2^64
  let ip := w 136 % 2^64
  have p : Path m ⟨x, 0x1002b7, 0, []⟩
      ⟨cmp x (w 168) 27, if ss = 27 then 0x1002c2 else 0x1002fd, 0, []⟩ 2 := by
    refine .step a (.step b ?_)
    simp only [act, cmp, ServicePlatformFrontSave.flags, decide_eq_true_eq]
    exact .refl _
  by_cases hs : ss = 27
  · rw [ite_eq_left hs] at p
    have q : Path m ⟨cmp x (w 168) 27, 0x1002c2, 0, []⟩
        ⟨cmp x (w 160) 0x204000, if sp < 0x204000 then 0x1002fd else 0x1002d0, 0, []⟩ 2 := by
      refine .step c (.step d ?_)
      change Path m ⟨_, if decide (sp < 0x204000) then 0x1002fd else 0x1002d0, 0, []⟩ _ 0
      simp only [decide_eq_true_eq]
      exact .refl _
    by_cases lo : sp < 0x204000
    · rw [ite_eq_left lo] at q
      exact ⟨_, 4, by decide, p.trans q, zero⟩
    rw [ite_eq_right lo] at q
    have r : Path m ⟨cmp x (w 160) 0x204000, 0x1002d0, 0, []⟩
        ⟨cmp x (w 160) 0x205000, if 0x205000 < sp then 0x1002fd else 0x1002de, 0, []⟩ 2 := by
      refine .step e (.step f ?_)
      have above : (¬ sp < 0x205000 ∧ sp ≠ 0x205000) ↔ 0x205000 < sp := by omega
      change Path m ⟨_, if !decide (sp < 0x205000) && !decide (sp = 0x205000) then
        0x1002fd else 0x1002de, 0, []⟩ _ 0
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, above]
      exact .refl _
    by_cases hi : 0x205000 < sp
    · rw [ite_eq_left hi] at r
      exact ⟨_, 6, by decide, (p.trans q).trans r, zero⟩
    rw [ite_eq_right hi] at r
    have s : Path m ⟨cmp x (w 160) 0x205000, 0x1002de, 0, []⟩
        ⟨cmp x (w 136) 0x200000, if ip < 0x200000 then 0x1002fd else 0x1002ec, 0, []⟩ 2 := by
      refine .step g (.step h ?_)
      change Path m ⟨_, if decide (ip < 0x200000) then 0x1002fd else 0x1002ec, 0, []⟩ _ 0
      simp only [decide_eq_true_eq]
      exact .refl _
    by_cases below : ip < 0x200000
    · rw [ite_eq_left below] at s
      exact ⟨_, 8, by decide, ((p.trans q).trans r).trans s, zero⟩
    rw [ite_eq_right below] at s
    have outside : ¬ ip < 0x201000 := by
      intro inside
      change BootInterrupt.valid ss sp ip = false at bad
      simp [BootInterrupt.valid, hs, Nat.le_of_not_lt lo, Nat.le_of_not_lt hi,
        Nat.le_of_not_lt below, inside] at bad
    have t : Path m ⟨cmp x (w 136) 0x200000, 0x1002ec, 0, []⟩
        ⟨cmp x (w 136) 0x201000, 0x1002fd, 0, []⟩ 2 := by
      refine .step i (.step j ?_)
      change Path m ⟨_, if decide (ip < 0x201000) then 0x1002fa else 0x1002fd, 0, []⟩ _ 0
      rw [decide_eq_false outside]
      exact .refl _
    exact ⟨_, 10, by decide, (((p.trans q).trans r).trans s).trans t, zero⟩
  · rw [ite_eq_right hs] at p
    exact ⟨_, 2, by decide, p, zero⟩

#print axioms invalid
end FormLang.Architecture.ServicePlatformVoluntaryRefuse
