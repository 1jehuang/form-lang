import FormLang.Architecture.ServiceResidentCold
import FormLang.Architecture.ServiceResidentCommon
import FormLang.Architecture.ServiceResidentProbeFrame
import FormLang.Architecture.ServicePilotProbeBoot

/-! One resident PT_LOAD, initial scrub, fault probe, three-tick spinner,
then arm vector 129 in the returned machine. No fresh load or substituted
empty BSS at the controller handoff. The probe relations use the existing
shared code template. Common certifies the exact sites and user bytes,
not equality of the two ELF files. Assumes successful supervisor accesses,
projected calls, and delivery at the selected interrupt boundaries.
No execution of firmware or physical timer liveness is inferred. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Startup
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLoadedRun (load)
open ServicePilotProbeCall (Stage Fault after)
open ServicePilotProbeTimer (Path)
open ServicePilotProbeArm (arm)
open ServicePilotProbeBoot (Plan)
open ServicePilotRecurring (counter)

/-- The service can now accept a header, with the original controller text,
account and packet BSS, user text and scheduler backing words still intact. -/
structure Armed (ram : Bytes) (y : XSt) : Prop where
  stack : y.r RSP = 0x11b020
  source : ServicePilotFrameMachine.Source resident y
  peer : y.m.mem (BootPair.token false + 16) = BootPair.token true
  vector : y.m.mem 0x117000 = 129
  idle : y.m.mem 0x113000 = 0
  clean : ServicePilotReentry.Zero y
  zero : counter y = 0
  high : ∀ a, 0x11b020 ≤ a → y.m.mem a = word (load resident ram) a

structure Run (ram : Bytes) (x : XSt) (p : Plan) (y : XSt) : Prop where
  sites : Common.Sites
  image : ServicePilotRetirement.Checks resident
  code : resident.extract 0x19000 0x191a2 = ServicePilotWitnessElf.pilot.extract 0x19000 0x191a2
  path : ∃ w u t z o v i j d e g q r,
    Cold.Reset ram x w ∧ Fault ram w p.scratch p.flags u t z o ∧
    Path ram (after w 6 0x1003b8 o) p.timer v i j d e g q r ∧
    y = arm (after (after w 6 0x1003b8 o) 32 0x1003c9 r)
  armed : Armed ram y

theorem boot (ram : Bytes) (x : XSt) (p : Plan) : ∃ y, Run ram x p y := by
  obtain ⟨w,r⟩ := Cold.boot ram x
  have stage : Stage ram w := ⟨Common.source.mp r.source, r.peer,
    (Common.text ram w).mp (fun a lo _ => r.high a (by omega)), r.idle⟩
  obtain ⟨u,t,z,o,ud⟩ := ServicePilotProbeCall.fault stage p.scratch p.flags
  obtain ⟨v,i,j,d,e,g,q,a,timer⟩ := ServicePilotProbeTimer.timer ud.returned.stage p.timer
  have ready := ServicePilotProbeArm.ready timer.returned.handoff
  have cnt := timer.returned.count.trans (ud.returned.count.trans r.zero)
  refine ⟨_,Common.probe_sites,resident_checks,Common.guest,
    ⟨w,u,t,z,o,v,i,j,d,e,g,q,a,r,ud,timer,rfl⟩,
    timer.returned.sp,Common.source.mpr ready.live.source,ready.live.peer,ready.live.vector,
    ready.idle,ready.zero,(ServicePilotProbeArm.count _).trans cnt,?_⟩
  intro addr lo
  exact (ServicePilotProbeArm.only _ addr (by omega)).trans ((ProbeFrame.timer timer addr lo).trans
    ((ProbeFrame.fault ud addr lo).trans (r.high addr lo)))

#print axioms boot
end FormLang.Architecture.ServiceResidentWitnessElf.Startup
