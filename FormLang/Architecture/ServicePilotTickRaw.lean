import FormLang.Architecture.ServicePilotTickFinish
import FormLang.Architecture.ServicePilotTickOutcome
import FormLang.Architecture.ServicePilotPeerIdle

namespace FormLang.Architecture.ServicePilotTickRaw
open Backend.X64 Sys.KService
open ServicePilotHistory (Setup Returned Round)
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotRecurring (input counter reuse_at)
open ServicePilotRestoreRaw (raw off)

abbrev result (s : Setup) (prev : XSt) (q : Request) (o : XSt) :=
  raw o (input prev q s.layout).m.mem

/-- The charged endpoint supplies its own live state. Transfer only caller
observations and the reference instruction bound from the original round. -/
theorem returned {ram s prev q next b u z out m credit w v o}
    (call : SafeCall ram s prev q next b u z out m)
    (sync : ServicePilotTickSync.Sync credit z w)
    (done : ServicePilotTickFinish.Done ram s prev q u w v o) :
    Returned s prev q (result s prev q o) b ∧ (result s prev q o).m.mem 0x113000 = 0 ∧
    ServicePilotTickOutcome.Same (input prev q s.layout) out o := by
  have e := call.execution
  have ref : Round ram s prev q (result s prev q out) b := ⟨u,z,out,m,e,rfl,call.cost⟩
  have r := ref.returned
  have same := ServicePilotTickOutcome.compare_results e.result done.result
  have idle := ServicePilotPeerIdle.at_endpoint ServicePilotRetirement.pilot_checks
    e.start.context done.endpoint done.exit
  obtain ⟨live,clean,count⟩ := reuse_at e.start done.endpoint done.exit done.result
  have p := ServicePilotLoadedRequest.placed prev q _ _ s.layout.ret s.layout.dev
    e.start.entry.small s.layout.hi
  have low := s.layout.lo
  have high := s.layout.hi
  have before : counter (input prev q s.layout) = counter prev := p.below _ (by omega)
  have device (a : Nat) (ha : 0x11b020 ≤ a) :
      (result s prev q o).m.mem a = (input prev q s.layout).m.mem a :=
    (off _ _ (by unfold ServicePilotKeptMasked.Masked; omega)).trans
      (done.result.above a (by rw [p.stack]; omega))
  exact ⟨⟨live, clean, count.trans (congrArg (fun n => (n+1)%W64) before),
    same.response.symm.trans r.answer, r.cost, same.sp.symm.trans r.sp, device,
    fun a ha ok => (device a ha).trans (p.outside a (by omega) ok)⟩,
    (off _ _ (by decide)).trans (idle.trans sync.idle), same⟩

#print axioms returned
end FormLang.Architecture.ServicePilotTickRaw
