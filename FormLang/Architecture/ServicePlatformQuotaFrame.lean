import FormLang.Backend.X64QuotaAccess

namespace FormLang.Architecture.ServicePlatformQuotaFrame
open Backend.X64
open Dispatch.Low (translate)

private theorem step_frame {x t i ins a} (stack : 48 ≤ XSt.r x RSP) (h : Quota.Access.Confined x t i ins)
    (outside : Quota.Low.Outside x a) (unchanged : Quota.Low.Unchanged i a) :
    (exec1 ins t).m.mem a = t.m.mem a := by
  cases ins <;> try rfl
  case ldz => exact False.elim h
  case stn => exact False.elim h
  case cmovb => rw [exec1]; split <;> rfl
  case ld d r =>
    have tr := translate (m := t.m) (a := t.m.reg r) (w := false) h.2
    simp only [exec1, x86, X86.step, tr]
  case pop =>
    have tr := translate (m := t.m) (a := t.m.reg RSP) (w := false) h.2
    simp only [exec1, XSt.set, x86, X86.step, tr]
  case st r s =>
    obtain ⟨⟨k, lo, hi, eq⟩, hit⟩ := h
    have ne : a ≠ t.m.reg r := fun ha => unchanged k lo hi (ha.trans eq)
    have tr := translate (m := t.m) (a := t.m.reg r) (w := true) hit
    simp only [exec1, x86, X86.step, tr, X86.upd, ite_eq_right ne]
  case push r =>
    obtain ⟨⟨k, lt, eq⟩, sp, hit⟩ := h
    have ne : a ≠ t.r RSP - 8 := by unfold Quota.Low.Outside at outside; omega
    let s := t.set RSP (t.r RSP - 8)
    have reg : s.m.reg RSP = t.r RSP - 8 := by change s.r RSP = _; simp [s]
    have tr := translate (m := s.m) (a := t.r RSP - 8) (w := true) hit
    change (x86 (.st RSP r) s).m.mem a = s.m.mem a
    simp only [x86, X86.step, reg, tr, X86.upd, ite_eq_right ne]

/-- Every decoded quota prefix preserves cells outside the stack and quota writes. -/
theorem prefix_frame {b i op body x m pc t k} (d : Quota.Low.Decoded b i op body)
    (e : Quota.Low.Entry x m i) (path : XSteps (Quota.Low.text body) 0 x pc t k) :
    ∀ a, Quota.Low.Outside x a → Quota.Low.Unchanged i a → t.m.mem a = x.m.mem a := by
  intro a outside unchanged
  suffices ∀ {p u q v n}, XSteps (Quota.Low.text body) p u q v n →
      ∀ {j}, XSteps (Quota.Low.text body) 0 x p u j → v.m.mem a = u.m.mem a from
    this path .refl
  intro p u q v n run
  induction run with
  | refl => intros; rfl
  | step fetch next _ ih =>
    intro j pre
    have safe := (Quota.Access.prefix_safe d e pre).2.2 _ fetch
    exact (ih (pre.trans (.one fetch next))).trans (step_frame e.stack.1 safe outside unchanged)

end FormLang.Architecture.ServicePlatformQuotaFrame
