import FormLang.Architecture.ServiceResidentAdvanceLeaf
import FormLang.Architecture.ServiceResidentAdvanceIdle
import FormLang.Architecture.ServiceResidentAdvanceEmpty
import FormLang.Architecture.ServiceResidentAdvanceDistance

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
open Dispatch.Low (touch)

/-- After a drained batch the low-dword reload and zero test are part
of the execution. Stop before the first instruction of the NEXT writer. -/
structure Vacant (x y : XSt) (ptr m : Nat) (c : Call) : Prop where
  miss : ∃ u, Scheduler.Miss (touch x 0x11af98) u m c ∧ y = idleEnd u
  zero : m = 0
  probes : c.probes = 16
  cur : c.output.mem CUR = ptr
  table : Scheduler.Table y ptr 0
  frame : Scheduler.Frame x y
  ports : Transmit.Ports y
  regs : y.r 0 = 0 ∧ y.r 1 = 0 ∧ y.r 13 = 0 ∧ y.r 14 = 0
  path : Span 286 (.caller ⟨0x11eb05,x⟩) (.caller ⟨0x11eb26,y⟩)

theorem empty {x : XSt} {ptr m c} (code : Code x.m.mem) (sp : x.r RSP = 0x11af90)
    (zero : x.r 14 = 0) (ports : Transmit.Ports x) (active : Scheduler.Active x ptr m)
    (inv : Invocation 16 64 ptr (maskFlag m) c) (no : c.output.regs 20 = 0) :
    ∃ y, Vacant x y ptr m c := by
  have table : Scheduler.Active (touch x 0x11af98) ptr m :=
    ⟨active.toTable.transport fun _ _ => rfl, active.mask⟩
  obtain ⟨u,r⟩ := Scheduler.miss table sp inv no
  obtain ⟨distance,cur⟩ := drained active.index inv no
  obtain ⟨frame,flag,uart,mask,test,gp⟩ := idle_end r sp zero ports
  have cell : u.m.mem 0x11af98 % 2^32 = 0 := by
    rw [ServiceResident.Abort.spill r sp]
    change x.r 14 % 2^32 = 0
    rw [zero]
  obtain ⟨tail,rcx⟩ := reloaded (Packet.Code.frame (x := touch x 0x11af98) code r.call.frame)
    (r.call.frame.sp.trans sp) r.result cell
  rw [cur] at gp
  refine ⟨idleEnd u,⟨u,r,rfl⟩,r.zero,distance,cur,gp,frame,uart,
    ⟨test,rcx,mask.trans r.zero,flag⟩,?_⟩
  obtain ⟨q,w,nat,ra,rfl⟩ := r.call.path
  have body := called (site := .idle) (x := touch x 0x11af98) sp table.toTable nat ra
  rw [distance] at body
  exact ((idle code sp).join body).join tail

#print axioms Vacant
#print axioms empty

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
