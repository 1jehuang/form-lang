import FormLang.Architecture.ServiceResidentCuts
import FormLang.Architecture.ServiceResidentStaged
import FormLang.Architecture.ServiceResidentReset
import FormLang.Architecture.ServiceResidentCallsLive

/-! A paid invocation can be interrupted before any Invoke instruction,
including twice at the same boundary. Use the uninterrupted run only to
name cuts and count instructions. Only the actual endpoint, latest restore
and original caller's bytes feed resident retirement and the staging reset.
The shared timer model uses unshadowed single-source IRQ0 and successful
supervisor accesses. It is not a progress or latency model for hardware. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Preemption
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotNormal (guest)
open ServicePilotLoadedRun (load)
open ServicePilotLiveDecode (Text bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServiceResidentStage (Paid Ready Handoff layout)
open ServicePilotRetirement (Endpoint Completed)

structure Device where
  scratch : St
  gf : Nat → Nat
  plan : ServicePilotTickRound.Plan

def Device.setup (d : Device) : ServicePilotHistory.Setup := ⟨layout,d.scratch,d.gf⟩

/-- Stable at controller boundaries. The idle peer and clean private arena
are derived at boot and after actual retirement, not refreshed per call. -/
structure Fresh (ram : Bytes) (x : XSt) : Prop where
  text : Text (load resident ram) x
  idle : x.m.mem 0x113000 = 0
  clean : ServicePilotReentry.Zero x

variable {ram : Bytes} {x c z out y : XSt} {q : Request} {d : Device} {n i : Nat} {u : St}

theorem Fresh.transport (f : Fresh ram x)
    (keep : ∀ a, (a ≤ 0x113000 ∨ (0x200000 ≤ a ∧ a < 0x2001a2)) → y.m.mem a = x.m.mem a) :
    Fresh ram y := by
  refine ⟨fun a lo hi => (keep _ (.inr ⟨lo,hi⟩)).trans (f.text a lo hi),
    (keep _ (.inl (Nat.le_refl _))).trans f.idle,?_⟩
  intro a lo hi
  rw [Scrub.Low.byte,keep _ (.inl (by unfold cell; omega))]
  exact f.clean a lo hi

/-- The template's placement function is identity here, including every
staged byte and the actual return address, even on the length-zero path. -/
structure Reference (ram : Bytes) (q : Request) (c : XSt) (d : Device)
    (u : St) (z : XSt) (n : Nat) : Prop where
  ready : ServicePilotTickReady.Ready ram c
  fixed : ServicePilotRecurring.input c q layout = c
  entry : entryState d.setup c q u = guest resident c u
  uninterrupted : ∃ o, ServicePilotNormal.Execution resident q c d.scratch (bytes c) d.gf u z o n
  decoded : ServiceResidentCalls.Decoded resident ram (guest resident c u) z n

abbrev Template (ram : Bytes) (q : Request) (c : XSt) (d : Device)
    (u : St) (z : XSt) (n : Nat) (next o : XSt) :=
  SafeCall ram d.setup c q next (n+3) u z o n

private theorem reference (hand : Handoff q x c) (sp : x.r RSP = 0x11af90)
    (fresh : Fresh ram x) (d : Device) :
    ∃ u z n next o, Reference ram q c d u z n ∧ Template ram q c d u z n next o := by
  have here : Fresh ram c := fresh.transport fun a h => h.elim
    (fun lo => hand.below a (by omega)) (fun high => hand.frame a (by omega) (by omega))
  have h := hand.input
  have ready : ServicePilotTickReady.Ready ram c :=
    ⟨⟨Common.source.mp h.loaded,h.peer,h.vector⟩,here.clean,(Common.text ram c).mp here.text,here.idle⟩
  have fixed := hand.fixed sp
  obtain ⟨u,z,t,n,e⟩ := ServicePilotNormal.execute resident_checks h d.scratch (bytes c) d.gf
  obtain ⟨next,b,v,w,o,m,cl⟩ := ready.call d.setup q h.small
  have p := cl.execution
  change ServicePilotNormal.Execution _ _ (ServicePilotRecurring.input c q layout) d.scratch _ d.gf _ _ _ _ at p
  rw [fixed] at p
  obtain ⟨rfl,entry,rfl,rfl⟩ := Same.agreement e p
  have eq := cl.cost
  subst b
  refine ⟨_,_,_,_,_,⟨ready,fixed,?_,⟨_,e⟩,
    ServiceResidentCalls.decoded resident_image e.start.entry e.run ?_⟩,cl⟩
  · change guest _ (ServicePilotRecurring.input c q layout) _ = _
    rw [fixed,← entry]
  · intro a lo hi
    exact (e.start.prepared.controller _ (by omega)).trans
      ((e.start.saved.controller _ (by omega)).trans (here.text _ lo hi))

structure Invocation (ram : Bytes) (q : Request) (c : XSt) (d : Device)
    (u : St) (z out : XSt) (n : Nat) : Prop where
  ref : Reference ram q c d u z n
  run : ∃ next o, ∃ cl : Template ram q c d u z n next o, ∃ v w,
    Path cl (d.plan n) v w ∧ v.cs = 0x23 ∧ w.m.mem 0x113000 = 0 ∧
    Endpoint resident q (guest resident c u) w ∧
    Completed resident q (guest resident c u) w v (bytes c) d.gf out

namespace Invocation
variable (e : Invocation ram q c d u z out n)
include e

theorem start : ServicePilotNormal.Started resident q c d.scratch u := by
  obtain ⟨_,r⟩ := e.ref.uninterrupted
  exact r.start

theorem cost : n + 3 ≤ 95*q.code.length + 78 ∧ n + 3 ≤ 24398 := by
  obtain ⟨_,r⟩ := e.ref.uninterrupted
  exact r.cost

theorem result : ServicePilotNormal.Result q c out := by
  obtain ⟨_,_,_,_,_,_,_,_,_,exit⟩ := e.run
  exact (e.start.finish exit).2

theorem idle : out.m.mem 0x113000 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,idle,endpoint,exit⟩ := e.run
  exact (ServicePilotPeerIdle.at_endpoint resident_checks e.start.context endpoint exit).trans idle

theorem fills : ServicePilotResetHits.Preserved resident out (ServiceResidentReset.prime out) := by
  obtain ⟨_,_,_,_,_,_,_,_,endpoint,exit⟩ := e.run
  have s := exit.terminal.toSupervisor
  have r := ServicePilotRecurring.retained_at resident_checks e.start.context endpoint exit
  refine ServicePilotResetHits.fills_preserved ⟨s.live.certified,r.tables,?_⟩ r.psc _
  rw [X86.root,r.cr3]; exact s.live.activeRoot

end Invocation

/-- Select arbitrary admissible cuts in the actual invoked payload. The
controller receives the result of the resumed RET and subsequent readback,
never a copied result or machine from the uninterrupted reference. -/
theorem invoke (paid : Paid i q x) (r : Ready x) (sp : x.r RSP = 0x11af90)
    (fresh : Fresh ram x) (zero : x.r 9 = 0) (d : Device) :
    ∃ c u z out n y, Handoff q x c ∧ Invocation ram q c d u z out n ∧
      ServiceResidentReset.Complete q x c out y := by
  obtain ⟨c,h⟩ := ServiceResidentStage.handoff paid r
  obtain ⟨u,z,n,next,o,ref,cl⟩ := reference h sp fresh d
  obtain ⟨v,w,path,cs,idle,endpoint⟩ := cut cl ref.ready.idle (d.plan n)
  rw [ref.entry] at endpoint
  obtain ⟨_,e⟩ := ref.uninterrupted
  obtain ⟨out,exit⟩ := ServicePilotRetirement.at_endpoint resident_checks e.start.context endpoint cs (bytes c) d.gf
  obtain ⟨y,post⟩ := ServiceResidentReset.at_endpoint r h zero e.start endpoint exit
  exact ⟨_,_,_,_,_,_,h,⟨ref,_,_,cl,v,w,path,cs,idle,endpoint,exit⟩,post⟩

#print axioms invoke
#print axioms Invocation.fills
end FormLang.Architecture.ServiceResidentWitnessElf.Preemption
