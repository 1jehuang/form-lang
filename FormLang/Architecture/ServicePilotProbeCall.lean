import FormLang.Architecture.ServicePilotProbeSetup
import FormLang.Architecture.ServicePilotProbeMarked
import FormLang.Architecture.ServicePilotProbeTrap
import FormLang.Architecture.ServicePilotProbeHandoff

/-! The two trusted supervisor CALL projections share a prologue and epilogue.
Carry the actual machine through the marker writes, and retain the post-reset
machine and its A/D bits when re-forming the raw caller interface. No fresh
ELF load, synthesized clean arena or supplied return-address read is needed. -/
namespace FormLang.Architecture.ServicePilotProbeCall
open Backend.X64
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open BootPair (token)
open ServicePilotLoadedRun (load)
open ServicePilotWitnessElf (pilot)
open ServicePilotProbeSetup (prepare)
open ServicePilotProbePoint (Point pc)
open ServicePilotProbeStart (Input Started)
open ServicePilotProbeRetire (Retired)
open ServicePilotProbeHandoff (Handoff)
open ServicePilotRecurring (counter)
open ServicePilotPrefixTimer (view)
open ServicePilotProbeTrap (trap ud)

structure Stage (ram : Bytes) (x : XSt) : Prop where
  source : ServicePilotFrameMachine.Source pilot x
  peer : x.m.mem (token false+16) = token true
  text : ServicePilotLiveDecode.Text (load pilot ram) x
  idle : x.m.mem 0x113000 = 0

structure Entered (ram : Bytes) (x : XSt) (v : Nat) (scratch u : St) (y : XSt) : Prop where
  input : Input x v
  started : Started x v scratch u
  path : ServicePilotProbeBytes.Path ram v (ServicePilotNormal.guest pilot x u) y
  point : Point ram x v 3 u y

variable {ram : Bytes} {x y z out : XSt} {v ra : Nat}

theorem enter (s : Stage ram x) (kind : v = 6 ∨ v = 32) (ra : Nat) (scratch : St) :
    ∃ u y, Entered ram (prepare x v ra) v scratch u y := by
  have h := ServicePilotProbeSetup.setup (v := v) (ra := ra) s.source s.peer
  obtain ⟨u,start⟩ := ServicePilotProbeStart.start h kind scratch
  have path := ServicePilotProbeBytes.run (ServicePilotProbeSetup.text v ra s.text) start kind
  have idle := (ServicePilotProbeSetup.idle x v ra).trans s.idle
  exact ⟨u,_,h,start,path,ServicePilotProbeMarked.marked h kind idle start path⟩

abbrev after (x : XSt) (v ra : Nat) (out : XSt) :=
  ServicePilotProbeHandoff.next (prepare x v ra) out

structure Back (ram : Bytes) (x : XSt) (v ra : Nat) (z out : XSt) : Prop where
  handoff : Handoff ram (prepare x v ra) v z out
  destination : z.m.mem (ServicePilotReset.suspended z + 48) = ra
  sp : (after x v ra out).r RSP = 0x11b020
  stage : Stage ram (after x v ra out)
  count : counter (after x v ra out) = counter x

theorem back {credit u tr} (p : Point ram (prepare x v ra) v credit u y)
    (saved : ServicePilotCallerFrame.Saved (prepare x v ra)) (kind : v = 6 ∨ v = 32)
    (r : Retired y tr z) : ∃ out, Back ram x v ra z out := by
  obtain ⟨out,h⟩ := ServicePilotProbeHandoff.finish p saved kind r
  refine ⟨out,h,?_,?_,⟨h.source,h.peer,h.text,h.idle⟩,
    h.count.trans (ServicePilotProbeSetup.counter x v ra)⟩
  · rw [h.ra,ServicePilotProbeSetup.sp,ServicePilotProbeSetup.ret]
  · exact h.sp.trans (by rw [ServicePilotProbeSetup.sp])

abbrev faultView (ram : Bytes) (u : St) (y : XSt) := view (load pilot ram) u y (pc 6)

/-- One linked vector-six probe. In particular the terminal guard reads one
from *both* marker slots, not just the expected vector. -/
structure Fault (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat)
    (u : St) (y z out : XSt) : Prop where
  entered : Entered ram (prepare x 6 0x1003b8) 6 scratch u y
  delivered : ud y (faultView ram u y) gf =
    some (ServicePilotProbeRetire.irq y (trap (faultView ram u y) gf))
  faultPC : (trap (faultView ram u y) gf).ip = 0x200017
  retired : Retired y (trap (faultView ram u y) gf) z
  returned : Back ram x 6 0x1003b8 z out

theorem fault (s : Stage ram x) (scratch : St) (gf : Nat → Nat) :
    ∃ u y z out, Fault ram x scratch gf u y z out := by
  obtain ⟨u,y,e⟩ := enter s (.inl (rfl : 6 = 6)) 0x1003b8 scratch
  have p := e.point
  have d := ServicePilotProbeTrap.delivered p gf
  obtain ⟨z,r⟩ := ServicePilotProbeRetire.retire (tr := trap (faultView ram u y) gf)
    p.irq.ready p.irq.root p.irq.peer (.inl rfl) p.vector p.irq.budget p.data p.stack
  obtain ⟨out,b⟩ := back p e.started.saved (.inl rfl) r
  exact ⟨u,y,z,out,e,d.1,d.2,r,b⟩

#print axioms enter
#print axioms back
#print axioms fault
end FormLang.Architecture.ServicePilotProbeCall
