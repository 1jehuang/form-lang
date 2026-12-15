import FormLang.Architecture.ServicePlatformShimLive

namespace FormLang.Architecture.ServicePlatformShimGuards
open Backend.X64 ServicePlatformShimLive
open ServicePlatformShimStep (Path act)
open Guest.Shim (cmp fetch expected branches)

def checked (x : XSt) := cmp (cmp (cmp x 7 255) 2 256) 1 256

private theorem site {x m} (h : Live x m) (pc r k d : Nat)
    (bound : x.r r ≤ k) (lo : 0x200000 ≤ pc) (hi : pc + 7 + 7 ≤ 0x200050)
    (compare : fetch expected pc = some (.cmp r k, 7))
    (jump : fetch expected (pc + 7) = some (.ja d, 2)) :
    Path pc x m (pc + 9) (cmp x r k) m 2 ∧ Live (cmp x r k) m := by
  have live : Live (cmp x r k) m := h.regs rfl h.cpl h.pk rfl rfl rfl
  refine ⟨.cons (q := pc + 7) (y := cmp x r k) (b := m) ?_ (.cons ?_ .done), live⟩
  · rw [h.code lo (by omega) compare]; rfl
  · rw [live.code (by omega) hi jump]
    simp only [act, branches, ite_eq_right (Nat.not_lt.mpr bound)]
    rfl

theorem guards {x m} (h : Live x m) (a : x.r 7 ≤ 255) (n : x.r 2 ≤ 256)
    (g : x.r 1 ≤ 256) :
    ServicePlatformShimStep.Path 0x200010 x m 0x20002b (checked x) m 6 ∧ Live (checked x) m := by
  obtain ⟨p, h₁⟩ := site h 0x200010 7 255 43 a (by decide) (by decide) rfl rfl
  obtain ⟨q, h₂⟩ := site h₁ 0x200019 2 256 34 n (by decide) (by decide) rfl rfl
  obtain ⟨s, h₃⟩ := site h₂ 0x200022 1 256 25 g (by decide) (by decide) rfl rfl
  exact ⟨p.append (q.append s), h₃⟩

#print axioms guards
end FormLang.Architecture.ServicePlatformShimGuards
