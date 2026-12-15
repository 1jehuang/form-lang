import FormLang.Architecture.ServicePilotProbeTimer
import FormLang.Architecture.ServicePilotProbeArm
import FormLang.Architecture.ServicePilotTickWindow

/-! One loader image, with no early vector-129 write and no second reset
substituted for the returned probe history. The pre-service gate uses the
three linked stores and the two trusted CALL projections in ProbeSetup.
Assume the selected user paths, completing supervisor accesses, and the
three unshadowed IRQ0 deliveries at the specified spinner boundaries.
This neither promises that the timer fires nor executes firmware or C. -/
namespace FormLang.Architecture.ServicePilotProbeBoot
open Backend.X64
open Sys.X86Trap (St)
open Sys.KServiceMailbox (Event)
open BootByteWalk (Bytes)
open ServicePilotLoadedRun (loadedSt)
open ServicePilotWitnessElf (pilot)
open ServicePilotRestoreRaw (raw)
open ServicePilotInitialArena (LoadedReset LoadedClean loaded_boot)
open ServicePilotProbeCall (Stage Fault after)
open ServicePilotProbeTimer (Path)
open ServicePilotProbeArm (arm)
open ServicePilotRecurring (counter)
open ServicePilotTickReady (Ready)
open ServicePilotTickWindow (Body)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)

structure Plan where
  scratch : St
  flags : Nat → Nat
  timer : ServicePilotProbeTimer.Plan

abbrev start (ram : Bytes) (x w : XSt) := raw w (loadedSt pilot x ram).m.mem
abbrev first (ram : Bytes) (x w : XSt) := (ServicePilotReturn.leave (start ram x w)).2

variable {ram : Bytes} {x w b : XSt} {p : Plan}

/-- Project the actual return word from the initial wipe. RSP is incremented
before the next projected CALL. No new instruction fetch or fill is implied. -/
theorem leave (r : LoadedReset ram x w) (h : LoadedClean ram (start ram x w)) :
    (ServicePilotReturn.leave (start ram x w)).1 = 0x1003a7 ∧
    (first ram x w).r RSP = 0x11b020 ∧ Stage ram (first ram x w) ∧
    counter (first ram x w) = 0 := by
  have addr : (start ram x w).m.mem (w.r RSP) = 0x1003a7 :=
    (ServicePilotRestoreRaw.off w _ (by rw [r.sp]; decide)).trans r.address
  have sp : w.r RSP + 8 = 0x11b020 := by rw [r.sp]
  have idle : (start ram x w).m.mem 0x113000 = 0 :=
    (ServicePilotRestoreRaw.off w _ (by decide)).trans r.tokenB
  exact ⟨addr,sp,⟨h.source.transport (fun _ _ => rfl) rfl,h.peer,h.text,idle⟩,h.zero⟩

/-- All three return sites and the two interrupts that actually dispatch
are part of the same startup witness. Neither probe counts as a normal call. -/
structure Startup (ram : Bytes) (x : XSt) (p : Plan) (b : XSt) : Prop where
  linked : ServicePilotProbeSetup.Sites
  path : ∃ w u t z o v i j d e g q r,
    LoadedReset ram x w ∧ LoadedClean ram (start ram x w) ∧
    (ServicePilotReturn.leave (start ram x w)).1 = 0x1003a7 ∧
    (first ram x w).r RSP = 0x11b020 ∧
    Fault ram (first ram x w) p.scratch p.flags u t z o ∧
    Path ram (after (first ram x w) 6 0x1003b8 o) p.timer v i j d e g q r ∧
    b = arm (after (after (first ram x w) 6 0x1003b8 o) 32 0x1003c9 r)
  ready : Ready ram b
  zero : counter b = 0
  stack : b.r RSP = 0x11b020

theorem boot (ram : Bytes) (x : XSt) (p : Plan) : ∃ b, Startup ram x p b := by
  obtain ⟨w,r,h⟩ := loaded_boot ram x
  obtain ⟨addr,sp,s,zero⟩ := leave r h
  obtain ⟨u,t,z,o,ud⟩ := ServicePilotProbeCall.fault s p.scratch p.flags
  obtain ⟨v,i,j,d,e,g,q,a,timer⟩ := ServicePilotProbeTimer.timer ud.returned.stage p.timer
  have cnt := timer.returned.count.trans (ud.returned.count.trans zero)
  have ready := ServicePilotProbeArm.ready timer.returned.handoff
  exact ⟨_,ServicePilotProbeSetup.linked,⟨w,u,t,z,o,v,i,j,d,e,g,q,a,r,h,addr,sp,ud,timer,rfl⟩,
    ready,(ServicePilotProbeArm.count _).trans cnt,timer.returned.sp⟩

/-- A finite event history after both probes, allowing different interrupt
plans on each admitted call. The bound adds two probe resets, four marker
stores and two probe dispatches, not a cycle or full-execution estimate. -/
structure Run (ram : Bytes) (x : XSt) (p : Plan) (f : Schedule) (plans : Plans)
    (es : List Event) (b mid y : XSt) (n d : Nat) : Prop where
  startup : Startup ram x p b
  body : Body ram b f plans es mid y n d
  dispatches : d + 2 ≤ 22
  work : n + 11283 * (3 + counter y) + 21 * (d + 2) + 4 + p.timer.jumps ≤ 221265 + p.timer.jumps

theorem Startup.run (s : Startup ram x p b) (f : Schedule) (plans : Plans) (es : List Event) :
    ∃ mid y n d, Run ram x p f plans es b mid y n d := by
  obtain ⟨mid,y,n,d,r⟩ := ServicePilotTickWindow.from_ready s.ready s.zero f plans es
  have := r.limit
  have := r.dispatches
  have := r.work
  exact ⟨mid,y,n,d,s,r,by omega,by omega⟩

theorem execute (ram : Bytes) (x : XSt) (p : Plan) (f : Schedule) (plans : Plans)
    (es : List Event) : ∃ b mid y n d, Run ram x p f plans es b mid y n d := by
  obtain ⟨b,s⟩ := boot ram x p
  exact ⟨b,s.run f plans es⟩

#print axioms leave
#print axioms boot
#print axioms Startup.run
#print axioms execute
end FormLang.Architecture.ServicePilotProbeBoot
