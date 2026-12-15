import FormLang.Architecture.ServicePlatformYieldText
import FormLang.Architecture.ServicePlatformInitBytes
import FormLang.Backend.X64DispatchAccess

namespace FormLang.Architecture.ServicePlatformSettleDispatchFrame
open Backend.X64 BootCallSite
open Dispatch.Low (translate)

private theorem floor_addr {i a} (ok : Dispatch.Access.Allowed i a true) : 0x101130 ≤ a := by
  have sp : 0x101130 ≤ BootWrapped.stack i - 48 := by cases i <;> decide
  have tok : 0x101130 ≤ BootPair.token i := by cases i <;> decide
  rcases ok with ⟨lo,_⟩ | rfl | ⟨_,rfl⟩ | ⟨bad,_⟩
  · exact Nat.le_trans sp lo
  · decide
  · exact tok
  · cases bad

private theorem step_frame {x i keep pc t n ins a} (h : Ready x i keep)
    (path : XSteps Dispatch.program 0 (issue service x) pc t n)
    (fetch : fetchX Dispatch.program pc = some ins) (low : a < 0x101130) :
    (exec1 ins t).m.mem a = t.m.mem a := by
  have e := (prepare h).2.1
  have safe := (Dispatch.Access.prefix_safe e path fetch).2
  have hit := fun {b w} (ev : Dispatch.Access.attempt t ins = some (b,w)) =>
    (Dispatch.Access.every_attempt e path fetch ev).2.1
  have away := fun {b} (ev : Dispatch.Access.attempt t ins = some (b,true)) =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le low (floor_addr (Dispatch.Access.service_attempt h path fetch ev).1))
  cases ins <;> try rfl
  case ld d r =>
    have hit := hit (b := t.m.reg r) (w := false) rfl
    have tr := translate (m := t.m) (a := t.m.reg r) (w := false) hit
    simp only [exec1, x86, X86.step, tr]
  case pop =>
    have hit := hit (b := t.m.reg RSP) (w := false) rfl
    have tr := translate (m := t.m) (a := t.m.reg RSP) (w := false) hit
    simp only [exec1, XSt.set, x86, X86.step, tr]
  case st r s =>
    have hit := hit (b := t.m.reg r) (w := true) rfl
    have ne := away (b := t.m.reg r) rfl
    have tr := translate (m := t.m) (a := t.m.reg r) (w := true) hit
    simp only [exec1, x86, X86.step, tr, X86.upd, ite_eq_right ne]
  case push r =>
    have hit := hit (b := t.r RSP - 8) (w := true) rfl
    have ne := away (b := t.r RSP - 8) rfl
    let s := t.set RSP (t.r RSP - 8)
    have reg : s.m.reg RSP = t.r RSP - 8 := by change s.r RSP = _; simp [s]
    have tr := translate (m := s.m) (a := t.r RSP - 8) (w := true) hit
    change (x86 (.st RSP r) s).m.mem a = s.m.mem a
    simp only [x86, X86.step, reg, tr, X86.upd, ite_eq_right ne]
  all_goals exact False.elim safe

/-- CALL and every dispatch prefix preserve words below the result slot. -/
theorem prefix_frame {x i keep pc t n} (h : Ready x i keep)
    (path : XSteps Dispatch.program 0 (issue service x) pc t n) :
    ∀ a, a < 0x101130 → t.m.mem a = x.m.mem a := by
  intro a low
  suffices ∀ {p u q v k}, XSteps Dispatch.program p u q v k →
      ∀ {j}, XSteps Dispatch.program 0 (issue service x) p u j → v.m.mem a = u.m.mem a by
    have sp : 0x101130 ≤ BootWrapped.stack i := by cases i <;> decide
    rw [this path .refl, (issued h).2.2.2.1, X86.upd, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le low sp))]
  intro p u q v k run
  induction run with
  | refl => intros; rfl
  | step fetch next _ ih =>
    intro j pre
    exact (ih (pre.trans (.one fetch next))).trans (step_frame h pre fetch low)

theorem code {x i keep pc t n} (h : Ready x i keep)
    (path : XSteps Dispatch.program 0 (issue service x) pc t n) :
    ServiceLoader.block (ServicePlatformInitBytes.byte t) 0x100640 73 =
      ServiceLoader.block (ServicePlatformInitBytes.byte x) 0x100640 73 := by
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext j
  unfold ServicePlatformInitBytes.byte
  rw [prefix_frame h path _ (by omega)]

#print axioms prefix_frame
#print axioms code
end FormLang.Architecture.ServicePlatformSettleDispatchFrame
