import FormLang.Architecture.ServicePlatformRejoin

namespace FormLang.Architecture.ServicePlatformVoluntaryPair
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformYieldRun ServicePlatformYieldTrace
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

private theorem stageRoot {o : Output} {e : Event} {m : Bytes}
    (run : stageAt false o e = some m) : o.cpu.m.cr3 = 0x103000 := by
  by_cases bad : o.cpu.m.cr3 = 0x103000
  · exact bad
  have ne : o.cpu.m.cr3 ≠ Sys.KBootPages.root (ServiceHandoff.jobId false) * 4096 := bad
  simp [stageAt, ne, guard, failure] at run

/-- The actual CALL takes RSI from the link in the same memory it projects. -/
private theorem link {o : Output} {e : Event} {m : Bytes} {c : Issued}
    (run : callAt false o e m = some c) :
    c.args.m.mem (c.args.m.mem BootInterrupt.current + 16) = c.args.r 6 := by
  simp only [callAt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at run
  obtain ⟨_,_,⟨_,_⟩,_,_,_,⟨_,_⟩,_,rfl⟩ := run
  rfl

theorem states {initial ram x scratch gf retire B lsr o e w q d v out}
    {p : ServiceRun.Pair staged B lsr} (h : ServicePlatform.Handoff initial ram)
    (r : ServicePlatformRejoin.Resumed ram x scratch gf retire p o e w q d v out) :
    ServicePlatformYieldState.State o e false ∧ ServicePlatformYieldState.State q d true := by
  have s := r.selected.delivered.resumed.selected
  obtain ⟨c,_,called,_⟩ := s.live.path
  have run := called.run
  simp only [runAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨m,stage,call⟩ := run
  have input := ServicePlatformYieldView.input_at false s.initial (stageRoot stage) s.delivered.normal
  have ready : ServicePlatformYieldWalk.Ready (ServicePlatformFirst.afterFetch o.ram) :=
    ⟨s.delivered.live.tables,s.delivered.live.marked⟩
  have same := outside_at false e 0x100295
  refine ⟨⟨input,⟨s.text,ready.stack fun a ha => s.delivered.outside a (by omega)⟩,
    s.root,?_,?_⟩,ServicePlatformBack.state h r.selected.delivered⟩
  · have other := (link call).trans called.ready.peer
    rw [called.saved, same BootInterrupt.current (by decide), show BootInterrupt.current = 0x101128 by rfl,
      input.current, same _ (by decide)] at other
    exact other
  · have peer := called.peer
    rw [called.saved, same _ (by decide)] at peer
    exact peer

#print axioms states
end FormLang.Architecture.ServicePlatformVoluntaryPair
