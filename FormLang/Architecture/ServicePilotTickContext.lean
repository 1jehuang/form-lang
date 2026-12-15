import FormLang.Architecture.ServicePilotInvokeSafety
import FormLang.Architecture.ServicePilotActiveOnly

namespace FormLang.Architecture.ServicePilotTickContext
open Backend.X64 ServicePilotInvokeSafety ServicePilotActiveOnly

private theorem step_key (i : XInstr) (x : XSt) : (exec1 i x).m.pkru = x.m.pkru := by
  cases i <;> try rfl
  case cmovb => simp only [exec1]; split <;> rfl
  all_goals
    simp only [exec1, x86, XSt.set, X86.step, subLd, subSt]
    split <;> rfl

private theorem path_key {P p x j y n} (path : XSteps P p x j y n) : y.m.pkru = x.m.pkru := by
  induction path with
  | refl => rfl
  | step _ _ _ ih => exact ih.trans (step_key _ _)

/-- The prefix inherits the guest key. Any inactive translation would survive
through the remaining instructions to RET, where the tag is empty. -/
theorem context {ram s prev q next b u z out m pc y k}
    (call : SafeCall ram s prev q next b u z out m)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (ServicePilotCallWarm.post
      (entryState s prev q u)) pc y k) :
    X86.pcid y.m = 0 ∧ y.m.pkru = 0 ∧ ∀ tag : Nat, tag ≠ 0 →
      (ServicePilotPrefixTimer.supervisor y).m.tlb tag = fun _ => none := by
  have e := call.execution
  have timer := (call.every seg).timer
  have loaded := call.decoded.run.trace_iff.mp seg
  obtain ⟨_, _, _, _, path, _, rest⟩ := ServicePilotGuestDecode.every_prefix
    ServicePilotInvokeBytes.pilot_check e.run ((ServicePilotLoadedText.trace_iff ram).mp loaded)
  have active : X86.pcid y.m = 0 := by
    rw [X86.pcid, timer.job, ← e.start.job]
    exact guest_pcid e
  refine ⟨active, (path_key path).trans (e.run.warm.pkru.trans e.start.entry.hk), ?_⟩
  intro tag ne
  apply prime_inactive (x := y) timer.ready tag (by rwa [active])
  funext v
  exact ServicePilotTextFetch.tlb_none_before rest (congrFun (ret_tlb e tag ne) v)

#print axioms context
end FormLang.Architecture.ServicePilotTickContext
