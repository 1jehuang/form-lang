import FormLang.Architecture.ServiceResidentBurst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open Interrupt (Mark Located)
open Burst (put)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u : St}
  {c next z o : XSt} {b n : Nat} {a : Mark} {cl : SafeCall ram s c q next b u z o n}

/-- Continuing timer dispatch on the fixed 64-bit resident projection. -/
theorem dispatch (m : Bytes) (loc : Located cl a)
    (irq : ServicePilotPrefixTimer.Prefix (load pilot ram) a.restore (put m a.cpu) a.pc a.index a.credit)
    (idle : c.m.mem 0x113000 = 0) (more : 1 < a.credit) (cap : a.credit ≤ 3) (t : Tick) :
    ∃ y v, Switch ram s t a.restore a.pc (put m a.cpu) (a.credit-1) y v := by
  have peer : (put m a.cpu).m.mem 0x113000 = 0 := by
    change a.cpu.m.mem 0x113000 = 0
    cases loc with
    | first _ _ seg => exact (ServicePilotTickOperand.peer cl seg).trans idle
    | afterTick point => exact point.matched.sync.idle
  obtain ⟨h,d,r⟩ := ServicePilotTickReturn.run_more irq peer more
    (Nat.lt_of_le_of_lt cap (by decide)) s.gf t.irr t.raised
  obtain ⟨_,empty,key⟩ := Burst.inactive m loc
  have active : X86.pcid (put m a.cpu).m = 0 := by
    rw [X86.pcid, irq.job, ServicePilotSupContext.pilot_cr3]; rfl
  obtain ⟨x,v,ld,restore,_,cold⟩ := ServicePilotTickCold.fresh r irq.ready key
    (fun tag ne => ServicePilotActiveOnly.prime_inactive (x := put m a.cpu) irq.ready tag
      (by rwa [active]) (empty tag ne)) t.scratch
  exact ⟨_,v,⟨h,d,x,r,ld,restore,rfl⟩,cold⟩

#print axioms dispatch
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
