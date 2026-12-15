import FormLang.Architecture.ServicePilotTickReplay
import FormLang.Architecture.ServicePilotTickPages

namespace FormLang.Architecture.ServicePilotFaultEmpty
open Backend.X64 X86 X86.Ni BootCacheLive ServicePilotInvokeSafety
open ServicePilotCallWarm (prime)

/-- The entry fill and CALL touch only the data and stack pages. -/
private theorem ret_empty {b q x z n} (e : ServicePilotGuestDecode.Entry b q x)
    (r : ServicePilotGuestDecode.Run b q x z n) : ∀ tag, z.m.tlb tag 0x202 = none := by
  let u := (prime x).set 0 0x200005
  let v := u.set RSP (u.r RSP - 8)
  have addr : v.m.reg RSP = 0x204ff8 := by
    change v.r RSP = _
    have sp : (prime x).r RSP = 0x205000 := e.sp
    simp [v, u, show RSP ≠ 0 by decide, sp]
  intro tag
  rw [r.returned.stable.tlb]
  refine (ServicePilotTlbKeep.step_keep (i := .st RSP 0) trivial v.m (q := tag)
    (v := 0x202) ?_).trans ?_
  · intro a h
    change some (v.m.reg RSP) = some a at h
    rw [addr] at h; cases h; decide

  · change (xmiss x.m 0x201000 false).2.1 tag 0x202 = none
    rw [ServicePilotTlbKeep.xmiss_other _ _ _ (by decide), e.ht]

/-- Any cached guard translation would persist along the suffix to RET. -/
theorem before {ram s prev q next b u z out m pc y k}
    (call : SafeCall ram s prev q next b u z out m)
    (seg : ServicePilotTickReplay.Segment (entryState s prev q u) pc y k) :
    ∀ tag, y.m.tlb tag 0x202 = none := by
  have e := call.execution
  have loaded := call.decoded.run.trace_iff.mp seg
  obtain ⟨_, _, _, _, _, _, rest⟩ := ServicePilotGuestDecode.every_prefix
    ServicePilotInvokeBytes.pilot_check e.run ((ServicePilotLoadedText.trace_iff ram).mp loaded)
  exact fun tag => ServicePilotTextFetch.tlb_none_before rest (ret_empty e.start.entry e.run tag)

/-- Resumed caches admit only data and stack translations, even at global tags. -/
theorem resumed {x : Backend.X64.XSt} (ok : ServicePilotTickPages.Valid x.m.tlb) :
    ∀ tag, x.m.tlb tag 0x202 = none := by
  intro tag
  cases hit : x.m.tlb tag 0x202 with
  | none => rfl
  | some e =>
    rcases (ok tag _ e hit).1 with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction

#print axioms before
#print axioms resumed
end FormLang.Architecture.ServicePilotFaultEmpty
