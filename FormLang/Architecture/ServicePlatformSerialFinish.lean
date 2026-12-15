import FormLang.Architecture.ServicePlatformTerminal

namespace FormLang.Architecture.ServicePlatformSerialFinish
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open BootSerialReturn (Within)
open ServicePlatformRun (Started)
open ServicePlatformFinal (Complete)

/-- Recover the certificate for the actual final result on this schedule. -/
theorem of_final {initial ram mode scratch gf B lsr s last t f n g l r}
    (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (retire : BootInterrupt.Hook) (w : Within B lsr)
    (ok : ServicePlatformFinalRun.run ram scratch gf lsr s last t f n g l = some r) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      Complete ram x scratch gf retire p k j s last t r ∧
      s.length = k+49 ∧ f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m := by
  obtain ⟨p,x,k,j,st,io,all⟩ := ServicePlatformFinal.execute h ready scratch gf retire w
  have checks := (ServicePlatformFinal.exact_length h st w s last t f n g l).mp (by rw [ok]; rfl)
  obtain ⟨a,c⟩ := all s last t checks.1
  rw [c.exact, ite_eq_left checks.2] at ok
  obtain rfl := Option.some.inj ok
  exact ⟨p,x,k,j,st,io,c,checks⟩

/-- The terminal certificate identifies both the returned state and the replies. -/
theorem of_run {initial ram mode scratch gf B lsr s last t f n g l i u replies}
    (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (retire : BootInterrupt.Hook) (w : Within B lsr)
    (ok : ServicePlatformTerminalRun.run ram scratch gf lsr s last t f n g l i = some (u,replies)) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat) (r : ServicePlatformFinalRun.End),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      ServicePlatformTerminal.Finished ram x scratch gf retire p k j s last t r u ∧
      replies = r.replies ∧ s.length = k+49 ∧ f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m ∧
      i = ServicePlatformDone.fuel p j := by
  have prior := ok
  rw [ServicePlatformTerminalRun.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at prior
  obtain ⟨r,hr,_⟩ := prior
  obtain ⟨p,x,k,j,st,io,c,len,_⟩ := of_final h ready retire w hr
  obtain ⟨v,d⟩ := ServicePlatformTerminal.finish st c w
  rw [d.exact] at ok
  split at ok
  · next checks =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨p,x,k,j,r,st,io,d,rfl,len,checks⟩
  · contradiction

#print axioms of_final
#print axioms of_run
end FormLang.Architecture.ServicePlatformSerialFinish
