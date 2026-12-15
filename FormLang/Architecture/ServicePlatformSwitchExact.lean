import FormLang.Architecture.ServicePlatformSwitchStep
import FormLang.Architecture.ServicePlatformSwitchWidths

namespace FormLang.Architecture.ServicePlatformSwitchExact
open ServicePlatformSwitchStep ServicePlatformSwitchDecode

theorem span {n bs s tail t} (ok : run n bs s = some (tail,t)) :
    n + tail.length ≤ bs.length ∧ bs.length ≤ 8*n + tail.length := by
  induction n generalizing bs s with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at ok
    simp [ok.1]
  | succ n ih =>
    cases h : decode bs with
    | none => simp [run, h] at ok
    | some step =>
      obtain ⟨op,len,rest⟩ := step
      rw [run, h] at ok
      have := ih (bs := rest) (s := act op len s) ok
      have := ServicePlatformSwitchWidths.width h
      omega

private theorem unique {n j bs s t u} (a : run n bs s = some ([],t))
    (b : run j bs s = some ([],u)) : j = n := by
  induction n generalizing j bs s with
  | zero =>
    have := span a
    have := span b
    omega
  | succ n ih =>
    cases j with
    | zero =>
      have := span a
      have := span b
      omega
    | succ j =>
      cases h : decode bs with
      | none => simp [run, h] at a
      | some step =>
        obtain ⟨op,len,rest⟩ := step
        rw [run, h] at a b
        exact congrArg Nat.succ (ih (bs := rest) (s := act op len s) (j := j) a b)

private theorem consumed {pc dst n code x m v} (ok : window pc dst n code x m = some v) :
    ∃ t, run n code.data.toList ⟨x,pc,m⟩ = some ([],t) := by
  unfold window at ok
  cases h : run n code.data.toList ⟨x,pc,m⟩ with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨tail,t⟩ := pair
    cases tail with
    | nil => exact ⟨t,rfl⟩
    | cons => rw [h] at ok; contradiction

theorem exact {pc dst n code x m y p} (ok : window pc dst n code x m = some (y,p)) (j : Nat) :
    window pc dst j code x m = if j = n then some (y,p) else none := by
  split
  · subst j
    exact ok
  · rename_i ne
    cases h : window pc dst j code x m with
    | none => rfl
    | some v =>
      obtain ⟨_,a⟩ := consumed ok
      obtain ⟨_,b⟩ := consumed h
      exact (ne (unique a b)).elim

#print axioms span
#print axioms exact
end FormLang.Architecture.ServicePlatformSwitchExact
