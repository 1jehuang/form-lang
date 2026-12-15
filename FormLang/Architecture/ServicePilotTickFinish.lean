import FormLang.Architecture.ServicePilotTickSync
import FormLang.Architecture.ServicePilotTickRet

namespace FormLang.Architecture.ServicePilotTickFinish
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open ServicePilotHistory (Setup)
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotLoadedRun (load)
open ServicePilotNormal (guest)
open ServicePilotRecurring (input)
open ServicePilotRetirement (Endpoint Completed callee at_endpoint pilot_checks)
open ServicePilotTickSync (Sync)
open ServicePilotWitnessElf (pilot)

/-- Retire from the synchronized machine and the latest restore, but return
through the frame saved by the original invocation. -/
structure Done (ram : BootByteWalk.Bytes) (s : Setup) (prev : XSt) (q : Request)
    (u : St) (w : XSt) (v : St) (o : XSt) : Prop where
  ret : ServicePilotTickRet.Exit ram q w
  endpoint : let x := input prev q s.layout; Endpoint pilot q (guest pilot x u) w
  exit : let x := input prev q s.layout; Completed pilot q (guest pilot x u) w v (load pilot ram) s.gf o
  target : let x := input prev q s.layout;
    ∃ r, XSteps Scrub.reset 0
      (ServicePilotReset.enter (ServicePilotResetHits.prime (callee pilot (load pilot ram) v w s.gf)))
      28 r 11283 ∧ ServicePilotReturn.finish pilot r = some (x.m.mem (x.r RSP),o)
  result : let x := input prev q s.layout; ServicePilotNormal.Result q x o

theorem finish {ram s prev q next b u z out m n w} {v : St}
    (call : SafeCall ram s prev q next b u z out m) (sync : Sync n z w)
    (cs : v.cs = 0x23) : ∃ o, Done ram s prev q u w v o := by
  have e := call.execution
  have text := (call.decoded.run.every_prefix call.decoded.run.invoke).text
  have ret := ServicePilotTickRet.run e.run sync.agrees sync.ready sync.valid sync.key
    (sync.text text) sync.privateEq
  have endpoint : Endpoint pilot q (guest pilot (input prev q s.layout) u) w :=
    ⟨ret.int, ret.ready, ret.stack, sync.job.trans e.start.job.symm,
      sync.record.trans (e.run.preserved _ (by decide)),
      sync.peer.trans (e.run.preserved _ (by decide)),
      fun a ha => (sync.controller a ha).trans (e.run.preserved a (by omega)),
      ret.answer, ret.canonical⟩
  obtain ⟨o, exit⟩ := at_endpoint pilot_checks e.start.context endpoint cs (load pilot ram) s.gf
  obtain ⟨target, result⟩ := e.start.finish exit
  exact ⟨o, ret, endpoint, exit, target, result⟩

#print axioms finish
end FormLang.Architecture.ServicePilotTickFinish
