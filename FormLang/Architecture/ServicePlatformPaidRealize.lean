import FormLang.Architecture.ServicePlatformPaidTerminal
import FormLang.Architecture.ServicePlatformPaidBudget
import FormLang.Architecture.ServicePlatformSerialCosts

namespace FormLang.Architecture.ServicePlatformPaidRealize
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformSerialBudget (Costs)

variable {initial ram : Bytes} {x : XSt} {k j n l i : Nat} {lsr : Nat → Nat}
  {s : Schedule} {b : ByteArray} {regs : Sys.KAdmission.Mem}

/-- Price the live execution on a ready extension, then transfer only its consumed prefix. -/
theorem realize (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k)
    (len : s.length = k+49) (costs : Costs lsr j n l i) (scratch : St) (gf : Nat → Nat)
    (last : Batch) (t : Tenant) : ∃ u,
      ServicePlatformPaidTerminal.run ram scratch gf lsr s last t 60 (12627+n) 62 (12627+l) i =
      some (u,(ServiceDma.run (requests last s) ram).2) ∧ u.reads = j := by
  obtain ⟨B,cur⟩ := ServicePlatformSerialBudget.cursor_eq costs
  obtain ⟨good,w,same,_⟩ := ServicePlatformSerialExtend.extend cur
  obtain ⟨p,y,q,a,st,io,all⟩ := ServicePlatformPaidTerminal.execute h ServiceModeSwitch.witness
    scratch gf ServiceResume.silent w
  have eq := (st.launch ram gf).unique launch
  obtain ⟨r,u,d⟩ := all s last t (by rw [len,eq.2]) regs
  have moved : Costs good j n l i := ServicePlatformSerialCosts.move costs
    (fun z lt => by rw [same z lt])
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ServicePlatformSerialBudget.unique
    (ServicePlatformPaidBudget.actual p w io) moved
  have ok := ServicePlatformPaidTerminal.exact d 60 (12627+p.a.m) 62 (12627+p.d.m)
    (ServicePlatformDone.fuel p a)
  rw [ite_eq_left (And.intro rfl ⟨rfl,rfl,rfl,rfl⟩),d.replies] at ok
  refine ⟨u,ServicePlatformPaidTerminal.transfer ok ?_,d.report.reads⟩
  intro z lt
  rw [d.report.reads] at lt
  exact (same z lt).symm

#print axioms realize
end FormLang.Architecture.ServicePlatformPaidRealize
