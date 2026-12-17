import FormLang.Architecture.ServiceResidentReclaimBody

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServiceResidentReset (enter issue)
open Scrub (reset)

/-- At every cut of the backend reset, even without a complete path,
prove the live instruction and all translated operands using the same
stack and staging memory. In particular no access to a bank row or to
the return word is permitted inside the reset. -/
theorem boundary {x : XSt} {p t k} (h : Ready x) (obj : Object x.m.mem)
    (steps : XSteps reset 0 (enter x) p t k) : Boundary x p t := by
  have lo := h.lo
  have al := h.align
  have entered := issue h.toCallReady
  have hot : ∀ a, region (x.r RSP) a → ∀ w, Hit (enter x).m a w := by
    intro a ha w
    apply entered.stable.hit
    rcases ha with stack | data
    · exact h.stack a stack.1 (by omega) w
    · exact h.data a data.1 data.2 w
  have abi := entered.abi
  obtain ⟨st,frame,acc⟩ := Scrub.Low.Access.bounded abi.sp abi.arg abi.count
    (by omega) (by omega) (by decide) (by intros; left; omega)
    (by intros; right; omega) hot steps
  have code : Object t.m.mem := by
    apply obj.keep
    intro a ha
    rw [frame _ (by unfold region; omega), entered.mem]
    simp only [X86.upd,ite_eq_right (show a ≠ x.r RSP-8 by omega),
      ite_eq_right (show a ≠ x.r RSP+8 by omega),ite_eq_right (show a ≠ x.r RSP+16 by omega)]
  refine ⟨entered.stable.trans st,frame,code,?_⟩
  intro i f
  refine ⟨?_,acc i f⟩
  apply ServicePlatformInitDecode.instruction (n := 100) _ (fnCode_xok Scrub.native_lowers) f
  rw [show ServiceLoader.block (Prime.image t.m.mem) 0x1006c0 100 = _ from code]
  exact Scrub.reset_encoded

#print axioms boundary

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
