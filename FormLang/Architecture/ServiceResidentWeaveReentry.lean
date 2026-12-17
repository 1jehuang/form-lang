import FormLang.Architecture.ServiceResidentBurst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPoint (Inactive)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {u v : St}
  {x y : XSt} {pc left : Nat} {tick : Tick}

/-- Return guarantees for a supplied switch in the fixed 64-bit resident projection. -/
theorem restored (sw : Switch ram s tick u pc x left y v) (off : Inactive x) :
    ServicePilotTickIret.Allowed v ∧ v.cs = 0x23 ∧ v.ss = 0x1b ∧ Inactive y := by
  obtain ⟨h,d,t,r,ld,restore,rfl⟩ := sw.path
  obtain ⟨a,rr,allowed⟩ := r.restored tick.scratch
  have eq : a = v := Option.some.inj (rr.execute.symm.trans restore.execute)
  exact ⟨eq ▸ allowed, restore.cs, restore.ss,
    fun p ne => ServicePilotTickPsc.returned r ld ne (off p ne)⟩

#print axioms restored
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
