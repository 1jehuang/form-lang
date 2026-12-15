import FormLang.Architecture.ServicePilotTickPoint
import FormLang.Architecture.ServicePilotTickPsc

/-! Each timer is an alternative to the next live user instruction. A request
is a raised unshadowed IRQ0 in the single-source model and an arbitrary
scratch snapshot for restore, not an assumption of a successful return.
The recorded stack and CR3 and the later live machine refer to one dispatch.
No claim about physical recognition, EOI delivery or elapsed time. -/
namespace FormLang.Architecture.ServicePilotTickSwitch
open Backend.X64 Sys.KService
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickPoint (Point)
open ServicePilotPrefixTimer (view)
open ServicePilotTickReturn (Returned)
open ServicePilotTickReturn renaming post → reloadState
open ServicePilotTickUser (user)

structure Tick where
  irr : Nat → Bool
  raised : irr 0 = true
  scratch : St

/-- The saved frame is taken from the current machine, not a fresh copy of
its reference. The two projections of IRET share the post-dispatch state. -/
structure Switch (ram : Bytes) (s : ServicePilotHistory.Setup) (tick : Tick)
    (v : St) (pc : Nat) (x : XSt) (left : Nat) (w : XSt) (a : St) : Prop where
  path : ∃ h d t, Returned x pc (view (load pilot ram) v x pc) s.gf tick.irr h d left ∧
    ServicePilotTickPath.Loaded x pc (reloadState d) t ∧
    ServicePilotTickRestore.Restored x pc (reloadState d) tick.scratch a ∧ w = user t a
  fresh : ServicePilotTickCold.Fresh left x w

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {prev next z out x y w : XSt} {b m k pc credit p n : Nat}
  {call : SafeCall ram s prev q next b u z out m}

/-- At the first boundary, the disabled peer follows from the incoming
round, not from any machine produced by the dispatch. -/
theorem first (c : SafeCall ram s prev q next b u z out m) (idle : prev.m.mem 0x113000 = 0)
    (seg : Segment (entryState s prev q u) pc y k) (tick : Tick) :
    ∃ x v, Switch ram s tick u pc y 2 x v ∧ Point c v 2 pc y x k := by
  have zero := (ServicePilotTickOperand.peer c seg).trans idle
  obtain ⟨h,d,r⟩ := ServicePilotTickReturn.run (c.every seg).timer zero s.gf tick.irr tick.raised
  obtain ⟨t,v,ld,restore,allowed,cold⟩ := ServicePilotTickCold.after_tick c seg r tick.scratch
  have syn := ServicePilotTickSync.start cold
  exact ⟨user t v,v,⟨⟨h,d,t,r,ld,restore,rfl⟩,cold.toFresh⟩,
    ServicePilotTickReplay.here c seg syn,allowed,restore.cs,restore.ss,
    fun tag ne => ServicePilotTickPsc.returned r ld ne (ServicePilotTickPoint.before c seg tag ne)⟩

/-- The second interrupt uses only facts re-established at the current
point, even if the first return already refilled both private pages. -/
theorem second (r : Point call v 2 pc y x k) (tick : Tick) :
    ∃ w a, Switch ram s tick v pc x 1 w a ∧ Point call a 1 pc y w k := by
  have syn := r.matched.sync
  obtain ⟨h,d,run⟩ := ServicePilotTickReturn.run_more r.timer syn.idle (by decide) (by decide)
    s.gf tick.irr tick.raised
  obtain ⟨t,a,ld,restore,allowed,fresh⟩ := ServicePilotTickCold.fresh run syn.ready syn.key syn.primed
    tick.scratch
  exact ⟨user t a,a,⟨⟨h,d,t,run,ld,restore,rfl⟩,fresh⟩,
    ServicePilotTickReplay.here call r.matched.reference (syn.again fresh),
    allowed,restore.cs,restore.ss,
    fun tag ne => ServicePilotTickPsc.returned run ld ne (r.inactive tag ne)⟩

#print axioms first
#print axioms second
end FormLang.Architecture.ServicePilotTickSwitch
