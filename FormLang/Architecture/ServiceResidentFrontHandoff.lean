import FormLang.Architecture.ServiceResidentHelloStop
import FormLang.Architecture.ServiceResidentHelloCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce

/-- A prefix reaching either greeting exit agrees with the complete walk. -/
theorem tx_handoff {ram cpu plan x p st n u} (boot : Startup.Run ram cpu plan x)
    (set : Prime.Setup x p) (ran : Hello.run p.mem st n (Hello.start p) = some u) :
    (u.pc = 0x11e21d → u.sp = 0x11b018 ∧ u.sent = Hello.bytes) ∧
    (u.pc = 0x1003da → ServiceResidentBus.Certified (Hello.returned x p u) 0x1003da false 20523) := by
  obtain ⟨j, pass, ys, walk, _⟩ := ServiceResident.Abort.finite st 0 _ (Traffic.send_fixed Hello.bytes)
  obtain ⟨v, ev⟩ := Hello.evidence boot set walk
  have agree (done : Hello.stopped u.pc) : u = v := by
    have cost := (Hello.exact ev.steps ev.endAt.stop n).mp ⟨u, ran, done⟩
    rw [cost, ev.steps] at ran
    exact (Option.some.inj ran).symm
  constructor
  · intro pc
    have eq := agree (.inl pc)
    subst u
    cases pass with
    | false => exact absurd (pc.symm.trans (ev.endAt.rejected rfl).1) (by decide)
    | true =>
      obtain ⟨_, sp, _, _, sent⟩ := ev.endAt.accepted rfl
      exact ⟨sp, sent⟩
  · intro pc
    have eq := agree (.inr pc)
    subst u
    cases pass with
    | true => exact absurd (pc.symm.trans (ev.endAt.accepted rfl).1) (by decide)
    | false =>
      have cert := (ev.failure rfl).2.2.2.2
      rw [pc] at cert
      exact cert

#print axioms tx_handoff
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
