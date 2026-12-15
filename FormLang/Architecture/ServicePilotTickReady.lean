import FormLang.Architecture.ServicePilotPeerIdle
import FormLang.Architecture.ServicePilotInvokeSafety

/-! Reusable raw call boundaries with one loaded pilot and an idle peer. -/
namespace FormLang.Architecture.ServicePilotTickReady
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotHistory (Setup Round Returned)
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotBootWindow (start)

structure Ready (ram : Bytes) (x : XSt) : Prop where
  live : ServicePilotRecurring.Live x
  zero : ServicePilotReentry.Zero x
  text : ServicePilotLiveDecode.Text (load pilot ram) x
  idle : x.m.mem 0x113000 = 0

variable {ram : Bytes} {x w y z out : XSt} {s : Setup} {q : Request} {b m : Nat} {u : St}

theorem boot (reset : ServicePilotInitialArena.Reset ram x w)
    (c : ServicePilotInitialArena.Clean ram (start ram x w)) : Ready ram (start ram x w) :=
  ⟨c.live,c.arena,c.text,(ServicePilotRestoreRaw.off _ _ (by decide)).trans reset.tokenB⟩

theorem Ready.next (r : Ready ram x) (small : q.code.length ≤ 256)
    (h : Returned s x q y b) (idle : y.m.mem 0x113000 = 0) : Ready ram y := by
  refine ⟨h.live,h.clean.arena,?_,idle⟩
  intro a lo hi
  have := s.layout.dev.upper
  exact (h.outside a (by omega) (.inr (by omega))).trans (r.text a lo hi)

theorem Ready.call (r : Ready ram x) (s : Setup) (q : Request) (small : q.code.length ≤ 256) :
    ∃ y b u z out m, SafeCall ram s x q y b u z out m := by
  obtain ⟨y,b,h⟩ := Round.total ram s r.live small
  obtain ⟨u,z,out,m,c⟩ := ServicePilotOneLoad.witnessed r.text r.live h
  exact ⟨y,b,u,z,out,m,c,ServicePilotInvokeStack.call c.execution,
    ServicePilotInvokeSafety.boundary c.execution c.decoded⟩

theorem Ready.normal (r : Ready ram x) (call : SafeCall ram s x q y b u z out m) :
    Ready ram y ∧ Returned s x q y b ∧ ServicePilotReentry.Local y := by
  have h : Round ram s x q y b := ⟨u,z,out,m,call.execution,call.rawState,call.cost⟩
  exact ⟨r.next call.execution.start.entry.small h.returned
    ((ServicePilotPeerIdle.round h).trans r.idle),h.returned,ServicePilotReentry.returned h⟩

#print axioms boot
#print axioms Ready.next
#print axioms Ready.call
#print axioms Ready.normal

end FormLang.Architecture.ServicePilotTickReady
